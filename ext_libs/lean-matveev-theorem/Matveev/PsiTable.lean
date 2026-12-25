module

public import Matveev.PsiFinite
set_option exponentiation.threshold 512

/-!
# `ψ(n) ≤ 1.03883 n` for `n ≤ 524288`: the numbers

Generated. Each `c_i` is one kernel check (`decide +kernel`) of a chunk of at most 4096 integers; see
`Matveev/PsiFinite.lean`. The entries `(j, u)` are: a block of length `2^j`, and the bit length of the
64th power of the product of its integers coprime to `A` (so that power is at most `2^u`).
-/

@[expose] public section

namespace Matveev

namespace PsiFinite

/-- The product of the primes up to `724`. -/
def A724 : ℕ :=
  9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

lemma A724_dvd : A724 ∣ Nat.factorial 1024 := by decide +kernel

lemma small_table : small 1024 0 1 = true := by decide +kernel

lemma psi_1024 : ∀ m ≤ 1024, Chebyshev.psi (m : ℕ) ≤ 1.03883 * m := by
  have h := small_sound (f := 1024) (n := 0) (L := 1) one_pos (by decide) (fun m hm ↦ ?_) small_table
  · simpa using h
  · have : m = 0 := by omega
    subst this
    simp [Chebyshev.psi]

lemma theta_6 : 64 * Chebyshev.theta (6 : ℕ) ≤ (315 : ℕ) * Real.log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, show primorial 6 = 30 by decide]
  have h : Nat.ble (Nat.pow 30 64) (Nat.pow 2 315) = true := by decide +kernel
  exact_mod_cast mul_log_le (Q := 30) (k := 64) (u := 315) (by norm_num) (Nat.le_of_ble_eq_true h)

lemma theta_36 : 64 * Chebyshev.theta (36 : ℕ) ≤ (2407 : ℕ) * Real.log 2 :=
  thk_sound (A := 30) (q := 6) (by decide) le_rfl theta_6 (l :=
    [(4, 1172), (3, 601), (2, 318), (1, 1)]) (by decide +kernel)

lemma theta_1024 : 64 * Chebyshev.theta (1024 : ℕ) ≤ (90857 : ℕ) * Real.log 2 :=
  thk_sound (A := 200560490130) (q := 36) (by decide +kernel) le_rfl theta_36 (l :=
    [(9, 44883), (8, 22804), (7, 11858), (6, 5709), (4, 1277), (3, 1279), (2, 640)]) (by decide +kernel)

lemma p_0 : P 1024 90857 := ⟨psi_1024, theta_1024⟩

lemma p_1 : P 2048 183414 :=
  chunk_sound (q := 1024) (s := 45) (t := 12) (v := 4) A724_dvd (by norm_num) p_0
    (by decide +kernel) (l :=
    [(3, 641), (3, 1283), (3, 1), (3, 1285), (3, 1287), (3, 644), (3, 1), (3, 646), (3, 1292),
     (3, 1294), (3, 648), (3, 649), (3, 649), (3, 650), (3, 1), (3, 651), (3, 651), (3, 652),
     (3, 653), (3, 654), (3, 654), (3, 655), (3, 655), (3, 656), (3, 1313), (3, 1314), (3, 658),
     (3, 1), (3, 659), (3, 660), (3, 1), (3, 1321), (3, 661), (3, 1323), (3, 1987), (3, 663),
     (3, 664), (3, 1328), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1333), (3, 668), (3, 668), (3, 1),
     (3, 669), (3, 1), (3, 670), (3, 671), (3, 1342), (3, 1343), (3, 672), (3, 1345), (3, 673),
     (3, 674), (3, 1), (3, 2023), (3, 1350), (3, 676), (3, 676), (3, 1), (3, 677), (3, 678),
     (3, 678), (3, 679), (3, 1358), (3, 680), (3, 680), (3, 1361), (3, 1), (3, 682), (3, 1363),
     (3, 1364), (3, 1365), (3, 683), (3, 684), (3, 1), (3, 1), (3, 1370), (3, 1371), (3, 1),
     (3, 1), (3, 687), (3, 1374), (3, 688), (3, 1), (3, 1376), (3, 689), (3, 690), (3, 690),
     (3, 1380), (3, 1), (3, 1), (3, 1383), (3, 1383), (3, 1), (3, 693), (3, 693), (3, 694),
     (3, 694), (3, 1), (3, 695), (3, 1), (3, 696), (3, 1392), (3, 2088), (3, 1), (3, 697),
     (3, 698), (3, 698), (3, 698), (3, 1), (3, 1398), (3, 1), (3, 1399), (3, 1), (3, 1), (3, 701),
     (3, 701), (3, 702), (3, 2105), (3, 702), (3, 703), (3, 703), (3, 1407), (3, 704), (3, 1)])
    (by decide +kernel) (by decide +kernel)

lemma p_2 : P 4096 372015 :=
  chunk_sound (q := 1024) (s := 64) (t := 16) (v := 5) A724_dvd (by norm_num) p_1
    (by decide +kernel) (l :=
    [(4, 1409), (4, 705), (4, 2823), (4, 1414), (4, 707), (4, 3540), (4, 709), (4, 709), (4, 710),
     (4, 1422), (4, 1423), (4, 1425), (4, 1426), (4, 1427), (4, 2142), (4, 1430), (4, 1431),
     (4, 717), (4, 2866), (4, 717), (4, 2872), (4, 2156), (4, 720), (4, 1439), (4, 2161),
     (4, 721), (4, 2165), (4, 1), (4, 723), (4, 724), (4, 2172), (4, 2173), (4, 1), (4, 1452),
     (4, 726), (4, 2180), (4, 728), (4, 728), (4, 2913), (4, 2187), (4, 2188), (4, 2920),
     (4, 1462), (4, 1463), (4, 1464), (4, 733), (4, 2198), (4, 1466), (4, 734), (4, 2203),
     (4, 2205), (4, 736), (4, 736), (4, 2209), (4, 1474), (4, 738), (4, 1476), (4, 2215), (4, 1),
     (4, 1479), (4, 2220), (4, 741), (4, 1482), (4, 1483), (4, 1484), (4, 742), (4, 1486),
     (4, 743), (4, 744), (4, 1489), (4, 1489), (4, 1490), (4, 1491), (4, 2238), (4, 1), (4, 2988),
     (4, 748), (4, 1), (4, 2245), (4, 2246), (4, 2248), (4, 1500), (4, 2250), (4, 1502), (4, 751),
     (4, 752), (4, 752), (4, 753), (4, 3763), (4, 1), (4, 1507), (4, 1508), (4, 2263), (4, 2264),
     (4, 1510), (4, 2267), (4, 756), (4, 1513), (4, 2271), (4, 1515), (4, 758), (4, 2274),
     (4, 759), (4, 2277), (4, 1519), (4, 1520), (4, 1), (4, 2281), (4, 761), (4, 2284), (4, 1524),
     (4, 762), (4, 2287), (4, 763), (4, 1526), (4, 764), (4, 3056), (4, 2293), (4, 1530),
     (4, 766), (4, 1), (4, 766), (4, 3064), (4, 2299), (4, 1), (4, 2302), (4, 1536), (4, 1536)])
    (by decide +kernel) (by decide +kernel)

lemma p_3 : P 8192 744801 :=
  chunk_sound (q := 1024) (s := 90) (t := 20) (v := 6) A724_dvd (by norm_num) p_2
    (by decide +kernel) (l :=
    [(5, 2306), (5, 4615), (5, 770), (5, 3083), (5, 3856), (5, 3860), (5, 1545), (5, 3094),
     (5, 2322), (5, 2324), (5, 3102), (5, 2328), (5, 3107), (5, 3109), (5, 3112), (5, 3115),
     (5, 2339), (5, 3899), (5, 3122), (5, 3125), (5, 1564), (5, 3913), (5, 3132), (5, 784),
     (5, 2353), (5, 2355), (5, 4713), (5, 3144), (5, 5506), (5, 1575), (5, 3152), (5, 3942),
     (5, 790), (5, 3158), (5, 2371), (5, 3163), (5, 2374), (5, 3167), (5, 1585), (5, 1586),
     (5, 3968), (5, 3970), (5, 3178), (5, 3976), (5, 3978), (5, 1593), (5, 3187), (5, 798),
     (5, 5584), (5, 3193), (5, 2397), (5, 3197), (5, 2400), (5, 3202), (5, 4004), (5, 4808),
     (5, 1604), (5, 2407), (5, 1606), (5, 2410), (5, 3216), (5, 3218), (5, 2415), (5, 4026),
     (5, 2418), (5, 2419), (5, 3227), (5, 4036), (5, 3231), (5, 3233), (5, 4852), (5, 3236),
     (5, 1620), (5, 1620), (5, 3242), (5, 811), (5, 3246), (5, 4059), (5, 2437), (5, 1626),
     (5, 3252), (5, 4881), (5, 1628), (5, 3258), (5, 2445), (5, 4077), (5, 3263), (5, 3265),
     (5, 817), (5, 4902), (5, 4087), (5, 3272), (5, 2455), (5, 1638), (5, 3277), (5, 1640),
     (5, 2460), (5, 4102), (5, 3283), (5, 822), (5, 3286), (5, 3288), (5, 823), (5, 2469),
     (5, 1647), (5, 4118), (5, 3296), (5, 4946), (5, 4124), (5, 3301), (5, 2477), (5, 2478),
     (5, 4131), (5, 3307), (5, 2481), (5, 1655), (5, 2484), (5, 2485), (5, 4143), (5, 3316),
     (5, 3317), (5, 830), (5, 2490), (5, 2492), (5, 4154), (5, 3325), (5, 832), (5, 4159)])
    (by decide +kernel) (by decide +kernel)

lemma p_4 : P 12288 1120415 :=
  chunk_sound (q := 1024) (s := 110) (t := 23) (v := 6) A724_dvd (by norm_num) p_3
    (by decide +kernel) (l :=
    [(7, 13325), (7, 10846), (7, 9193), (7, 13392), (7, 13412), (7, 10915), (7, 11772),
     (7, 12634), (7, 12654), (7, 13518), (7, 9305), (7, 12708), (7, 13576), (7, 11895),
     (7, 11064), (7, 10224), (7, 14503), (7, 10253), (7, 10266), (7, 12848), (7, 10293),
     (7, 12023), (7, 11179), (7, 11192), (7, 10343), (7, 12945), (7, 8641), (7, 8650), (7, 14721),
     (7, 12137), (7, 13020), (7, 12167)])
    (by decide +kernel) (by decide +kernel)

lemma p_5 : P 16384 1501124 :=
  chunk_sound (q := 1024) (s := 128) (t := 25) (v := 6) A724_dvd (by norm_num) p_4
    (by decide +kernel) (l :=
    [(7, 11310), (7, 13935), (7, 13950), (7, 10474), (7, 12233), (7, 13120), (7, 12259),
     (7, 9641), (7, 10527), (7, 11416), (7, 12308), (7, 12318), (7, 13211), (7, 9698), (7, 10590),
     (7, 8834), (7, 13262), (7, 11505), (7, 11515), (7, 15071), (7, 12423), (7, 9770), (7, 11556),
     (7, 15124), (7, 12466), (7, 10695), (7, 14271), (7, 10712), (7, 12508), (7, 13414),
     (7, 10740), (7, 9853)])
    (by decide +kernel) (by decide +kernel)

lemma p_6 : P 20480 1874709 :=
  chunk_sound (q := 1024) (s := 143) (t := 27) (v := 7) A724_dvd (by norm_num) p_5
    (by decide +kernel) (l :=
    [(8, 21522), (8, 21555), (8, 24287), (8, 24326), (8, 24361), (8, 21687), (8, 26243),
     (8, 25374), (8, 20871), (8, 19084), (8, 20021), (8, 26428), (8, 23723), (8, 23756),
     (8, 26530), (8, 23817)])
    (by decide +kernel) (by decide +kernel)

lemma p_7 : P 24576 2256858 :=
  chunk_sound (q := 1024) (s := 156) (t := 29) (v := 7) A724_dvd (by norm_num) p_6
    (by decide +kernel) (l :=
    [(8, 20178), (8, 23876), (8, 25745), (8, 23016), (8, 25806), (8, 23069), (8, 24942),
     (8, 22196), (8, 26853), (8, 23176), (8, 24127), (8, 19509), (8, 26969), (8, 26999),
     (8, 23297), (8, 22391)])
    (by decide +kernel) (by decide +kernel)

lemma p_8 : P 28672 2632283 :=
  chunk_sound (q := 1024) (s := 169) (t := 30) (v := 7) A724_dvd (by norm_num) p_7
    (by decide +kernel) (l :=
    [(8, 18680), (8, 22437), (8, 24332), (8, 21545), (8, 25317), (8, 23465), (8, 24427),
     (8, 20687), (8, 28238), (8, 25438), (8, 16975), (8, 21709), (8, 27398), (8, 23640),
     (8, 20822), (8, 30315)])
    (by decide +kernel) (by decide +kernel)

lemma p_9 : P 32768 3002458 :=
  chunk_sound (q := 1024) (s := 181) (t := 32) (v := 8) A724_dvd (by norm_num) p_8
    (by decide +kernel) (l :=
    [(8, 23703), (8, 21826), (8, 25643), (8, 20912), (8, 19978), (8, 23804), (8, 20010),
     (8, 24796), (8, 22907), (8, 25791), (8, 21986), (8, 24875), (8, 17234), (8, 25871),
     (8, 28768), (8, 22071)])
    (by decide +kernel) (by decide +kernel)

lemma p_10 : P 36864 3384786 :=
  chunk_sound (q := 1024) (s := 192) (t := 33) (v := 8) A724_dvd (by norm_num) p_9
    (by decide +kernel) (l :=
    [(9, 48033), (9, 54842), (9, 45288), (9, 48246), (9, 46382), (9, 42575), (9, 47478),
     (9, 49484)])
    (by decide +kernel) (by decide +kernel)

lemma p_11 : P 40960 3755588 :=
  chunk_sound (q := 1024) (s := 202) (t := 34) (v := 8) A724_dvd (by norm_num) p_10
    (by decide +kernel) (l :=
    [(9, 48575), (9, 46693), (9, 44807), (9, 44865), (9, 50777), (9, 45953), (9, 42090),
     (9, 47042)])
    (by decide +kernel) (by decide +kernel)

lemma p_12 : P 45056 4139735 :=
  chunk_sound (q := 1024) (s := 212) (t := 35) (v := 8) A724_dvd (by norm_num) p_11
    (by decide +kernel) (l :=
    [(9, 48078), (9, 53047), (9, 54093), (9, 48245), (9, 39426), (9, 47365), (9, 47416),
     (9, 46477)])
    (by decide +kernel) (by decide +kernel)

lemma p_13 : P 49152 4510326 :=
  chunk_sound (q := 1024) (s := 221) (t := 36) (v := 8) A724_dvd (by norm_num) p_12
    (by decide +kernel) (l :=
    [(9, 44547), (9, 43602), (9, 47616), (9, 42698), (9, 49701), (9, 47759), (9, 45817),
     (9, 48851)])
    (by decide +kernel) (by decide +kernel)

lemma p_14 : P 53248 4891774 :=
  chunk_sound (q := 1024) (s := 230) (t := 37) (v := 8) A724_dvd (by norm_num) p_13
    (by decide +kernel) (l :=
    [(9, 48898), (9, 51942), (9, 43992), (9, 43034), (9, 52087), (9, 48124), (9, 45159),
     (9, 48212)])
    (by decide +kernel) (by decide +kernel)

lemma p_15 : P 57344 5276975 :=
  chunk_sound (q := 1024) (s := 239) (t := 38) (v := 8) A724_dvd (by norm_num) p_14
    (by decide +kernel) (l :=
    [(9, 45238), (9, 43263), (9, 53372), (9, 43340), (9, 46403), (9, 49468), (9, 52543),
     (9, 51574)])
    (by decide +kernel) (by decide +kernel)

lemma p_16 : P 61440 5647388 :=
  chunk_sound (q := 1024) (s := 247) (t := 39) (v := 9) A724_dvd (by norm_num) p_15
    (by decide +kernel) (l :=
    [(9, 48582), (9, 46594), (9, 41560), (9, 54783), (9, 47718), (9, 44709), (9, 47795),
     (9, 38672)])
    (by decide +kernel) (by decide +kernel)

lemma p_17 : P 65536 6018017 :=
  chunk_sound (q := 1024) (s := 256) (t := 40) (v := 9) A724_dvd (by norm_num) p_16
    (by decide +kernel) (l :=
    [(9, 47864), (9, 44843), (9, 46917), (9, 47974), (9, 51071), (9, 40887), (9, 42963),
     (9, 48110)])
    (by decide +kernel) (by decide +kernel)

lemma p_18 : P 69632 6391753 :=
  chunk_sound (q := 1024) (s := 263) (t := 41) (v := 9) A724_dvd (by norm_num) p_17
    (by decide +kernel) (l :=
    [(10, 96319), (10, 100565), (10, 88367), (10, 88485)])
    (by decide +kernel) (by decide +kernel)

lemma p_19 : P 73728 6778850 :=
  chunk_sound (q := 1024) (s := 271) (t := 41) (v := 9) A724_dvd (by norm_num) p_18
    (by decide +kernel) (l :=
    [(10, 95818), (10, 99035), (10, 98127), (10, 94117)])
    (by decide +kernel) (by decide +kernel)

lemma p_20 : P 77824 7160631 :=
  chunk_sound (q := 1024) (s := 278) (t := 42) (v := 9) A724_dvd (by norm_num) p_19
    (by decide +kernel) (l :=
    [(10, 93199), (10, 97459), (10, 88233), (10, 102890)])
    (by decide +kernel) (by decide +kernel)

lemma p_21 : P 81920 7535864 :=
  chunk_sound (q := 1024) (s := 286) (t := 43) (v := 9) A724_dvd (by norm_num) p_20
    (by decide +kernel) (l :=
    [(10, 87401), (10, 94795), (10, 94901), (10, 98136)])
    (by decide +kernel) (by decide +kernel)

lemma p_22 : P 86016 7906443 :=
  chunk_sound (q := 1024) (s := 293) (t := 44) (v := 9) A724_dvd (by norm_num) p_21
    (by decide +kernel) (l :=
    [(10, 98245), (10, 87891), (10, 94269), (10, 90174)])
    (by decide +kernel) (by decide +kernel)

lemma p_23 : P 90112 8289118 :=
  chunk_sound (q := 1024) (s := 300) (t := 44) (v := 9) A724_dvd (by norm_num) p_22
    (by decide +kernel) (l :=
    [(10, 94467), (10, 99821), (10, 86255), (10, 102132)])
    (by decide +kernel) (by decide +kernel)

lemma p_24 : P 94208 8669094 :=
  chunk_sound (q := 1024) (s := 306) (t := 45) (v := 9) A724_dvd (by norm_num) p_23
    (by decide +kernel) (l :=
    [(10, 89583), (10, 91780), (10, 106654), (10, 91959)])
    (by decide +kernel) (by decide +kernel)

lemma p_25 : P 98304 9042012 :=
  chunk_sound (q := 1024) (s := 313) (t := 46) (v := 9) A724_dvd (by norm_num) p_24
    (by decide +kernel) (l :=
    [(10, 98396), (10, 96368), (10, 91157), (10, 86997)])
    (by decide +kernel) (by decide +kernel)

lemma p_26 : P 102400 9431199 :=
  chunk_sound (q := 1024) (s := 320) (t := 46) (v := 10) A724_dvd (by norm_num) p_25
    (by decide +kernel) (l :=
    [(10, 99820), (10, 90343), (10, 95744), (10, 103280)])
    (by decide +kernel) (by decide +kernel)

lemma p_27 : P 106496 9800408 :=
  chunk_sound (q := 1024) (s := 326) (t := 47) (v := 10) A724_dvd (by norm_num) p_26
    (by decide +kernel) (l :=
    [(10, 86319), (10, 90661), (10, 97141), (10, 95088)])
    (by decide +kernel) (by decide +kernel)

lemma p_28 : P 110592 10172973 :=
  chunk_sound (q := 1024) (s := 332) (t := 48) (v := 10) A724_dvd (by norm_num) p_27
    (by decide +kernel) (l :=
    [(10, 90886), (10, 94176), (10, 98536), (10, 88967)])
    (by decide +kernel) (by decide +kernel)

lemma p_29 : P 114688 10545651 :=
  chunk_sound (q := 1024) (s := 338) (t := 48) (v := 10) A724_dvd (by norm_num) p_28
    (by decide +kernel) (l :=
    [(10, 92256), (10, 95549), (10, 93475), (10, 91398)])
    (by decide +kernel) (by decide +kernel)

lemma p_30 : P 118784 10922705 :=
  chunk_sound (q := 1024) (s := 344) (t := 49) (v := 10) A724_dvd (by norm_num) p_29
    (by decide +kernel) (l :=
    [(10, 90391), (10, 97995), (10, 95917), (10, 92751)])
    (by decide +kernel) (by decide +kernel)

lemma p_31 : P 122880 11309525 :=
  chunk_sound (q := 1024) (s := 350) (t := 49) (v := 10) A724_dvd (by norm_num) p_30
    (by decide +kernel) (l :=
    [(10, 92821), (10, 96129), (10, 98358), (10, 99512)])
    (by decide +kernel) (by decide +kernel)

lemma p_32 : P 126976 11684436 :=
  chunk_sound (q := 1024) (s := 356) (t := 50) (v := 10) A724_dvd (by norm_num) p_31
    (by decide +kernel) (l :=
    [(10, 94172), (10, 95321), (10, 94304), (10, 91114)])
    (by decide +kernel) (by decide +kernel)

lemma p_33 : P 131072 12065813 :=
  chunk_sound (q := 1024) (s := 362) (t := 50) (v := 10) A724_dvd (by norm_num) p_32
    (by decide +kernel) (l :=
    [(10, 94435), (10, 99931), (10, 91300), (10, 95711)])
    (by decide +kernel) (by decide +kernel)

lemma p_34 : P 135168 12434036 :=
  chunk_sound (q := 1024) (s := 367) (t := 51) (v := 10) A724_dvd (by norm_num) p_33
    (by decide +kernel) (l :=
    [(11, 189442), (11, 178781)])
    (by decide +kernel) (by decide +kernel)

lemma p_35 : P 139264 12818479 :=
  chunk_sound (q := 1024) (s := 373) (t := 51) (v := 10) A724_dvd (by norm_num) p_34
    (by decide +kernel) (l :=
    [(11, 205208), (11, 179235)])
    (by decide +kernel) (by decide +kernel)

lemma p_36 : P 143360 13199502 :=
  chunk_sound (q := 1024) (s := 378) (t := 52) (v := 10) A724_dvd (by norm_num) p_35
    (by decide +kernel) (l :=
    [(11, 201346), (11, 179677)])
    (by decide +kernel) (by decide +kernel)

lemma p_37 : P 147456 13574881 :=
  chunk_sound (q := 1024) (s := 384) (t := 52) (v := 10) A724_dvd (by norm_num) p_36
    (by decide +kernel) (l :=
    [(11, 178798), (11, 196581)])
    (by decide +kernel) (by decide +kernel)

lemma p_38 : P 151552 13961039 :=
  chunk_sound (q := 1024) (s := 389) (t := 53) (v := 10) A724_dvd (by norm_num) p_37
    (by decide +kernel) (l :=
    [(11, 193520), (11, 192638)])
    (by decide +kernel) (by decide +kernel)

lemma p_39 : P 155648 14341446 :=
  chunk_sound (q := 1024) (s := 394) (t := 53) (v := 10) A724_dvd (by norm_num) p_38
    (by decide +kernel) (l :=
    [(11, 195057), (11, 185350)])
    (by decide +kernel) (by decide +kernel)

lemma p_40 : P 159744 14711647 :=
  chunk_sound (q := 1024) (s := 399) (t := 54) (v := 10) A724_dvd (by norm_num) p_39
    (by decide +kernel) (l :=
    [(11, 187762), (11, 182439)])
    (by decide +kernel) (by decide +kernel)

lemma p_41 : P 163840 15084852 :=
  chunk_sound (q := 1024) (s := 404) (t := 54) (v := 11) A724_dvd (by norm_num) p_40
    (by decide +kernel) (l :=
    [(11, 191487), (11, 181718)])
    (by decide +kernel) (by decide +kernel)

lemma p_42 : P 167936 15456619 :=
  chunk_sound (q := 1024) (s := 409) (t := 55) (v := 11) A724_dvd (by norm_num) p_41
    (by decide +kernel) (l :=
    [(11, 186341), (11, 185426)])
    (by decide +kernel) (by decide +kernel)

lemma p_43 : P 172032 15830263 :=
  chunk_sound (q := 1024) (s := 414) (t := 55) (v := 11) A724_dvd (by norm_num) p_42
    (by decide +kernel) (l :=
    [(11, 178947), (11, 194697)])
    (by decide +kernel) (by decide +kernel)

lemma p_44 : P 176128 16201288 :=
  chunk_sound (q := 1024) (s := 419) (t := 56) (v := 11) A724_dvd (by norm_num) p_43
    (by decide +kernel) (l :=
    [(11, 192664), (11, 178361)])
    (by decide +kernel) (by decide +kernel)

lemma p_45 : P 180224 16596476 :=
  chunk_sound (q := 1024) (s := 424) (t := 56) (v := 11) A724_dvd (by norm_num) p_44
    (by decide +kernel) (l :=
    [(11, 189683), (11, 205505)])
    (by decide +kernel) (by decide +kernel)

lemma p_46 : P 184320 16968926 :=
  chunk_sound (q := 1024) (s := 429) (t := 56) (v := 11) A724_dvd (by norm_num) p_45
    (by decide +kernel) (l :=
    [(11, 181107), (11, 191343)])
    (by decide +kernel) (by decide +kernel)

lemma p_47 : P 188416 17352131 :=
  chunk_sound (q := 1024) (s := 434) (t := 57) (v := 11) A724_dvd (by norm_num) p_46
    (by decide +kernel) (l :=
    [(11, 200482), (11, 182723)])
    (by decide +kernel) (by decide +kernel)

lemma p_48 : P 192512 17730414 :=
  chunk_sound (q := 1024) (s := 438) (t := 57) (v := 11) A724_dvd (by norm_num) p_47
    (by decide +kernel) (l :=
    [(11, 188496), (11, 189787)])
    (by decide +kernel) (by decide +kernel)

lemma p_49 : P 196608 18107105 :=
  chunk_sound (q := 1024) (s := 443) (t := 58) (v := 11) A724_dvd (by norm_num) p_48
    (by decide +kernel) (l :=
    [(11, 187700), (11, 188991)])
    (by decide +kernel) (by decide +kernel)

lemma p_50 : P 200704 18483316 :=
  chunk_sound (q := 1024) (s := 448) (t := 58) (v := 11) A724_dvd (by norm_num) p_49
    (by decide +kernel) (l :=
    [(11, 194785), (11, 181426)])
    (by decide +kernel) (by decide +kernel)

lemma p_51 : P 204800 18854518 :=
  chunk_sound (q := 1024) (s := 452) (t := 58) (v := 11) A724_dvd (by norm_num) p_50
    (by decide +kernel) (l :=
    [(11, 188345), (11, 182857)])
    (by decide +kernel) (by decide +kernel)

lemma p_52 : P 208896 19242153 :=
  chunk_sound (q := 1024) (s := 457) (t := 59) (v := 11) A724_dvd (by norm_num) p_51
    (by decide +kernel) (l :=
    [(11, 189784), (11, 197851)])
    (by decide +kernel) (by decide +kernel)

lemma p_53 : P 212992 19621340 :=
  chunk_sound (q := 1024) (s := 461) (t := 59) (v := 11) A724_dvd (by norm_num) p_52
    (by decide +kernel) (l :=
    [(11, 202537), (11, 176650)])
    (by decide +kernel) (by decide +kernel)

lemma p_54 : P 217088 19989792 :=
  chunk_sound (q := 1024) (s := 465) (t := 60) (v := 11) A724_dvd (by norm_num) p_53
    (by decide +kernel) (l :=
    [(11, 190389), (11, 178063)])
    (by decide +kernel) (by decide +kernel)

lemma p_55 : P 221184 20374712 :=
  chunk_sound (q := 1024) (s := 470) (t := 60) (v := 11) A724_dvd (by norm_num) p_54
    (by decide +kernel) (l :=
    [(11, 194091), (11, 190829)])
    (by decide +kernel) (by decide +kernel)

lemma p_56 : P 225280 20754524 :=
  chunk_sound (q := 1024) (s := 474) (t := 60) (v := 11) A724_dvd (by norm_num) p_55
    (by decide +kernel) (l :=
    [(11, 189835), (11, 189977)])
    (by decide +kernel) (by decide +kernel)

lemma p_57 : P 229376 21137179 :=
  chunk_sound (q := 1024) (s := 478) (t := 61) (v := 11) A724_dvd (by norm_num) p_56
    (by decide +kernel) (l :=
    [(11, 185562), (11, 197093)])
    (by decide +kernel) (by decide +kernel)

lemma p_58 : P 233472 21513530 :=
  chunk_sound (q := 1024) (s := 483) (t := 61) (v := 11) A724_dvd (by norm_num) p_57
    (by decide +kernel) (l :=
    [(11, 197231), (11, 179120)])
    (by decide +kernel) (by decide +kernel)

lemma p_59 : P 237568 21871007 :=
  chunk_sound (q := 1024) (s := 487) (t := 61) (v := 11) A724_dvd (by norm_num) p_58
    (by decide +kernel) (l :=
    [(11, 183816), (11, 173661)])
    (by decide +kernel) (by decide +kernel)

lemma p_60 : P 241664 22256436 :=
  chunk_sound (q := 1024) (s := 491) (t := 62) (v := 11) A724_dvd (by norm_num) p_59
    (by decide +kernel) (l :=
    [(11, 193219), (11, 192210)])
    (by decide +kernel) (by decide +kernel)

lemma p_61 : P 245760 22641248 :=
  chunk_sound (q := 1024) (s := 495) (t := 62) (v := 11) A724_dvd (by norm_num) p_60
    (by decide +kernel) (l :=
    [(11, 192340), (11, 192472)])
    (by decide +kernel) (by decide +kernel)

lemma p_62 : P 249856 23026578 :=
  chunk_sound (q := 1024) (s := 499) (t := 62) (v := 12) A724_dvd (by norm_num) p_61
    (by decide +kernel) (l :=
    [(11, 188015), (11, 197315)])
    (by decide +kernel) (by decide +kernel)

lemma p_63 : P 253952 23402084 :=
  chunk_sound (q := 1024) (s := 503) (t := 63) (v := 12) A724_dvd (by norm_num) p_62
    (by decide +kernel) (l :=
    [(11, 189414), (11, 186092)])
    (by decide +kernel) (by decide +kernel)

lemma p_64 : P 258048 23770022 :=
  chunk_sound (q := 1024) (s := 507) (t := 63) (v := 12) A724_dvd (by norm_num) p_63
    (by decide +kernel) (l :=
    [(11, 191960), (11, 175978)])
    (by decide +kernel) (by decide +kernel)

lemma p_65 : P 262144 24140728 :=
  chunk_sound (q := 1024) (s := 512) (t := 64) (v := 12) A724_dvd (by norm_num) p_64
    (by decide +kernel) (l :=
    [(11, 192201), (11, 178505)])
    (by decide +kernel) (by decide +kernel)

lemma p_66 : P 266240 24523433 :=
  chunk_sound (q := 1024) (s := 515) (t := 64) (v := 12) A724_dvd (by norm_num) p_65
    (by decide +kernel) (l :=
    [(12, 382705)])
    (by decide +kernel) (by decide +kernel)

lemma p_67 : P 270336 24915839 :=
  chunk_sound (q := 1024) (s := 519) (t := 64) (v := 12) A724_dvd (by norm_num) p_66
    (by decide +kernel) (l :=
    [(12, 392406)])
    (by decide +kernel) (by decide +kernel)

lemma p_68 : P 274432 25285607 :=
  chunk_sound (q := 1024) (s := 523) (t := 64) (v := 12) A724_dvd (by norm_num) p_67
    (by decide +kernel) (l :=
    [(12, 369768)])
    (by decide +kernel) (by decide +kernel)

lemma p_69 : P 278528 25662757 :=
  chunk_sound (q := 1024) (s := 527) (t := 65) (v := 12) A724_dvd (by norm_num) p_68
    (by decide +kernel) (l :=
    [(12, 377150)])
    (by decide +kernel) (by decide +kernel)

lemma p_70 : P 282624 26048464 :=
  chunk_sound (q := 1024) (s := 531) (t := 65) (v := 12) A724_dvd (by norm_num) p_69
    (by decide +kernel) (l :=
    [(12, 385707)])
    (by decide +kernel) (by decide +kernel)

lemma p_71 : P 286720 26421859 :=
  chunk_sound (q := 1024) (s := 535) (t := 65) (v := 12) A724_dvd (by norm_num) p_70
    (by decide +kernel) (l :=
    [(12, 373395)])
    (by decide +kernel) (by decide +kernel)

lemma p_72 : P 290816 26793365 :=
  chunk_sound (q := 1024) (s := 539) (t := 66) (v := 12) A724_dvd (by norm_num) p_71
    (by decide +kernel) (l :=
    [(12, 371506)])
    (by decide +kernel) (by decide +kernel)

lemma p_73 : P 294912 27158306 :=
  chunk_sound (q := 1024) (s := 543) (t := 66) (v := 12) A724_dvd (by norm_num) p_72
    (by decide +kernel) (l :=
    [(12, 364941)])
    (by decide +kernel) (by decide +kernel)

lemma p_74 : P 299008 27521320 :=
  chunk_sound (q := 1024) (s := 546) (t := 66) (v := 12) A724_dvd (by norm_num) p_73
    (by decide +kernel) (l :=
    [(12, 363014)])
    (by decide +kernel) (by decide +kernel)

lemma p_75 : P 303104 27904534 :=
  chunk_sound (q := 1024) (s := 550) (t := 67) (v := 12) A724_dvd (by norm_num) p_74
    (by decide +kernel) (l :=
    [(12, 383214)])
    (by decide +kernel) (by decide +kernel)

lemma p_76 : P 307200 28300983 :=
  chunk_sound (q := 1024) (s := 554) (t := 67) (v := 12) A724_dvd (by norm_num) p_75
    (by decide +kernel) (l :=
    [(12, 396449)])
    (by decide +kernel) (by decide +kernel)

lemma p_77 : P 311296 28664001 :=
  chunk_sound (q := 1024) (s := 557) (t := 67) (v := 12) A724_dvd (by norm_num) p_76
    (by decide +kernel) (l :=
    [(12, 363018)])
    (by decide +kernel) (by decide +kernel)

lemma p_78 : P 315392 29042585 :=
  chunk_sound (q := 1024) (s := 561) (t := 68) (v := 12) A724_dvd (by norm_num) p_77
    (by decide +kernel) (l :=
    [(12, 378584)])
    (by decide +kernel) (by decide +kernel)

lemma p_79 : P 319488 29443784 :=
  chunk_sound (q := 1024) (s := 565) (t := 68) (v := 12) A724_dvd (by norm_num) p_78
    (by decide +kernel) (l :=
    [(12, 401199)])
    (by decide +kernel) (by decide +kernel)

lemma p_80 : P 323584 29824309 :=
  chunk_sound (q := 1024) (s := 568) (t := 68) (v := 12) A724_dvd (by norm_num) p_79
    (by decide +kernel) (l :=
    [(12, 380525)])
    (by decide +kernel) (by decide +kernel)

lemma p_81 : P 327680 30213424 :=
  chunk_sound (q := 1024) (s := 572) (t := 68) (v := 12) A724_dvd (by norm_num) p_80
    (by decide +kernel) (l :=
    [(12, 389115)])
    (by decide +kernel) (by decide +kernel)

lemma p_82 : P 331776 30592362 :=
  chunk_sound (q := 1024) (s := 576) (t := 69) (v := 12) A724_dvd (by norm_num) p_81
    (by decide +kernel) (l :=
    [(12, 378938)])
    (by decide +kernel) (by decide +kernel)

lemma p_83 : P 335872 30966970 :=
  chunk_sound (q := 1024) (s := 579) (t := 69) (v := 12) A724_dvd (by norm_num) p_82
    (by decide +kernel) (l :=
    [(12, 374608)])
    (by decide +kernel) (by decide +kernel)

lemma p_84 : P 339968 31338406 :=
  chunk_sound (q := 1024) (s := 583) (t := 69) (v := 12) A724_dvd (by norm_num) p_83
    (by decide +kernel) (l :=
    [(12, 371436)])
    (by decide +kernel) (by decide +kernel)

lemma p_85 : P 344064 31718433 :=
  chunk_sound (q := 1024) (s := 586) (t := 70) (v := 12) A724_dvd (by norm_num) p_84
    (by decide +kernel) (l :=
    [(12, 380027)])
    (by decide +kernel) (by decide +kernel)

lemma p_86 : P 348160 32099993 :=
  chunk_sound (q := 1024) (s := 590) (t := 70) (v := 12) A724_dvd (by norm_num) p_85
    (by decide +kernel) (l :=
    [(12, 381560)])
    (by decide +kernel) (by decide +kernel)

lemma p_87 : P 352256 32481906 :=
  chunk_sound (q := 1024) (s := 593) (t := 70) (v := 12) A724_dvd (by norm_num) p_86
    (by decide +kernel) (l :=
    [(12, 381913)])
    (by decide +kernel) (by decide +kernel)

lemma p_88 : P 356352 32868883 :=
  chunk_sound (q := 1024) (s := 596) (t := 70) (v := 12) A724_dvd (by norm_num) p_87
    (by decide +kernel) (l :=
    [(12, 386977)])
    (by decide +kernel) (by decide +kernel)

lemma p_89 : P 360448 33233775 :=
  chunk_sound (q := 1024) (s := 600) (t := 71) (v := 12) A724_dvd (by norm_num) p_88
    (by decide +kernel) (l :=
    [(12, 364892)])
    (by decide +kernel) (by decide +kernel)

lemma p_90 : P 364544 33609634 :=
  chunk_sound (q := 1024) (s := 603) (t := 71) (v := 12) A724_dvd (by norm_num) p_89
    (by decide +kernel) (l :=
    [(12, 375859)])
    (by decide +kernel) (by decide +kernel)

lemma p_91 : P 368640 33992914 :=
  chunk_sound (q := 1024) (s := 607) (t := 71) (v := 12) A724_dvd (by norm_num) p_90
    (by decide +kernel) (l :=
    [(12, 383280)])
    (by decide +kernel) (by decide +kernel)

lemma p_92 : P 372736 34341012 :=
  chunk_sound (q := 1024) (s := 610) (t := 71) (v := 13) A724_dvd (by norm_num) p_91
    (by decide +kernel) (l :=
    [(12, 348098)])
    (by decide +kernel) (by decide +kernel)

lemma p_93 : P 376832 34732065 :=
  chunk_sound (q := 1024) (s := 613) (t := 72) (v := 13) A724_dvd (by norm_num) p_92
    (by decide +kernel) (l :=
    [(12, 391053)])
    (by decide +kernel) (by decide +kernel)

lemma p_94 : P 380928 35100914 :=
  chunk_sound (q := 1024) (s := 617) (t := 72) (v := 13) A724_dvd (by norm_num) p_93
    (by decide +kernel) (l :=
    [(12, 368849)])
    (by decide +kernel) (by decide +kernel)

lemma p_95 : P 385024 35477195 :=
  chunk_sound (q := 1024) (s := 620) (t := 72) (v := 13) A724_dvd (by norm_num) p_94
    (by decide +kernel) (l :=
    [(12, 376281)])
    (by decide +kernel) (by decide +kernel)

lemma p_96 : P 389120 35847844 :=
  chunk_sound (q := 1024) (s := 623) (t := 73) (v := 13) A724_dvd (by norm_num) p_95
    (by decide +kernel) (l :=
    [(12, 370649)])
    (by decide +kernel) (by decide +kernel)

lemma p_97 : P 393216 36252092 :=
  chunk_sound (q := 1024) (s := 627) (t := 73) (v := 13) A724_dvd (by norm_num) p_96
    (by decide +kernel) (l :=
    [(12, 404248)])
    (by decide +kernel) (by decide +kernel)

lemma p_98 : P 397312 36623344 :=
  chunk_sound (q := 1024) (s := 630) (t := 73) (v := 13) A724_dvd (by norm_num) p_97
    (by decide +kernel) (l :=
    [(12, 371252)])
    (by decide +kernel) (by decide +kernel)

lemma p_99 : P 401408 36997275 :=
  chunk_sound (q := 1024) (s := 633) (t := 73) (v := 13) A724_dvd (by norm_num) p_98
    (by decide +kernel) (l :=
    [(12, 373931)])
    (by decide +kernel) (by decide +kernel)

lemma p_100 : P 405504 37356011 :=
  chunk_sound (q := 1024) (s := 636) (t := 74) (v := 13) A724_dvd (by norm_num) p_99
    (by decide +kernel) (l :=
    [(12, 358736)])
    (by decide +kernel) (by decide +kernel)

lemma p_101 : P 409600 37734113 :=
  chunk_sound (q := 1024) (s := 640) (t := 74) (v := 13) A724_dvd (by norm_num) p_100
    (by decide +kernel) (l :=
    [(12, 378102)])
    (by decide +kernel) (by decide +kernel)

lemma p_102 : P 413696 38106533 :=
  chunk_sound (q := 1024) (s := 643) (t := 74) (v := 13) A724_dvd (by norm_num) p_101
    (by decide +kernel) (l :=
    [(12, 372420)])
    (by decide +kernel) (by decide +kernel)

lemma p_103 : P 417792 38491186 :=
  chunk_sound (q := 1024) (s := 646) (t := 74) (v := 13) A724_dvd (by norm_num) p_102
    (by decide +kernel) (l :=
    [(12, 384653)])
    (by decide +kernel) (by decide +kernel)

lemma p_104 : P 421888 38871348 :=
  chunk_sound (q := 1024) (s := 649) (t := 75) (v := 13) A724_dvd (by norm_num) p_103
    (by decide +kernel) (l :=
    [(12, 380162)])
    (by decide +kernel) (by decide +kernel)

lemma p_105 : P 425984 39254189 :=
  chunk_sound (q := 1024) (s := 652) (t := 75) (v := 13) A724_dvd (by norm_num) p_104
    (by decide +kernel) (l :=
    [(12, 382841)])
    (by decide +kernel) (by decide +kernel)

lemma p_106 : P 430080 39633730 :=
  chunk_sound (q := 1024) (s := 655) (t := 75) (v := 13) A724_dvd (by norm_num) p_105
    (by decide +kernel) (l :=
    [(12, 379541)])
    (by decide +kernel) (by decide +kernel)

lemma p_107 : P 434176 40023130 :=
  chunk_sound (q := 1024) (s := 658) (t := 75) (v := 13) A724_dvd (by norm_num) p_106
    (by decide +kernel) (l :=
    [(12, 389400)])
    (by decide +kernel) (by decide +kernel)

lemma p_108 : P 438272 40402014 :=
  chunk_sound (q := 1024) (s := 662) (t := 75) (v := 13) A724_dvd (by norm_num) p_107
    (by decide +kernel) (l :=
    [(12, 378884)])
    (by decide +kernel) (by decide +kernel)

lemma p_109 : P 442368 40782379 :=
  chunk_sound (q := 1024) (s := 665) (t := 76) (v := 13) A724_dvd (by norm_num) p_108
    (by decide +kernel) (l :=
    [(12, 380365)])
    (by decide +kernel) (by decide +kernel)

lemma p_110 : P 446464 41171414 :=
  chunk_sound (q := 1024) (s := 668) (t := 76) (v := 13) A724_dvd (by norm_num) p_109
    (by decide +kernel) (l :=
    [(12, 389035)])
    (by decide +kernel) (by decide +kernel)

lemma p_111 : P 450560 41540309 :=
  chunk_sound (q := 1024) (s := 671) (t := 76) (v := 13) A724_dvd (by norm_num) p_110
    (by decide +kernel) (l :=
    [(12, 368895)])
    (by decide +kernel) (by decide +kernel)

lemma p_112 : P 454656 41901034 :=
  chunk_sound (q := 1024) (s := 674) (t := 76) (v := 13) A724_dvd (by norm_num) p_111
    (by decide +kernel) (l :=
    [(12, 360725)])
    (by decide +kernel) (by decide +kernel)

lemma p_113 : P 458752 42275245 :=
  chunk_sound (q := 1024) (s := 677) (t := 77) (v := 13) A724_dvd (by norm_num) p_112
    (by decide +kernel) (l :=
    [(12, 374211)])
    (by decide +kernel) (by decide +kernel)

lemma p_114 : P 462848 42634061 :=
  chunk_sound (q := 1024) (s := 680) (t := 77) (v := 13) A724_dvd (by norm_num) p_113
    (by decide +kernel) (l :=
    [(12, 358816)])
    (by decide +kernel) (by decide +kernel)

lemma p_115 : P 466944 43012396 :=
  chunk_sound (q := 1024) (s := 683) (t := 77) (v := 13) A724_dvd (by norm_num) p_114
    (by decide +kernel) (l :=
    [(12, 378335)])
    (by decide +kernel) (by decide +kernel)

lemma p_116 : P 471040 43411486 :=
  chunk_sound (q := 1024) (s := 686) (t := 77) (v := 13) A724_dvd (by norm_num) p_115
    (by decide +kernel) (l :=
    [(12, 399090)])
    (by decide +kernel) (by decide +kernel)

lemma p_117 : P 475136 43792744 :=
  chunk_sound (q := 1024) (s := 689) (t := 78) (v := 13) A724_dvd (by norm_num) p_116
    (by decide +kernel) (l :=
    [(12, 381258)])
    (by decide +kernel) (by decide +kernel)

lemma p_118 : P 479232 44181495 :=
  chunk_sound (q := 1024) (s := 692) (t := 78) (v := 13) A724_dvd (by norm_num) p_117
    (by decide +kernel) (l :=
    [(12, 388751)])
    (by decide +kernel) (by decide +kernel)

lemma p_119 : P 483328 44562046 :=
  chunk_sound (q := 1024) (s := 695) (t := 78) (v := 13) A724_dvd (by norm_num) p_118
    (by decide +kernel) (l :=
    [(12, 380551)])
    (by decide +kernel) (by decide +kernel)

lemma p_120 : P 487424 44917458 :=
  chunk_sound (q := 1024) (s := 698) (t := 78) (v := 13) A724_dvd (by norm_num) p_119
    (by decide +kernel) (l :=
    [(12, 355412)])
    (by decide +kernel) (by decide +kernel)

lemma p_121 : P 491520 45310594 :=
  chunk_sound (q := 1024) (s := 701) (t := 78) (v := 13) A724_dvd (by norm_num) p_120
    (by decide +kernel) (l :=
    [(12, 393136)])
    (by decide +kernel) (by decide +kernel)

lemma p_122 : P 495616 45696724 :=
  chunk_sound (q := 1024) (s := 704) (t := 79) (v := 13) A724_dvd (by norm_num) p_121
    (by decide +kernel) (l :=
    [(12, 386130)])
    (by decide +kernel) (by decide +kernel)

lemma p_123 : P 499712 46080674 :=
  chunk_sound (q := 1024) (s := 706) (t := 79) (v := 13) A724_dvd (by norm_num) p_122
    (by decide +kernel) (l :=
    [(12, 383950)])
    (by decide +kernel) (by decide +kernel)

lemma p_124 : P 503808 46441832 :=
  chunk_sound (q := 1024) (s := 709) (t := 79) (v := 13) A724_dvd (by norm_num) p_123
    (by decide +kernel) (l :=
    [(12, 361158)])
    (by decide +kernel) (by decide +kernel)

lemma p_125 : P 507904 46823829 :=
  chunk_sound (q := 1024) (s := 712) (t := 79) (v := 13) A724_dvd (by norm_num) p_124
    (by decide +kernel) (l :=
    [(12, 381997)])
    (by decide +kernel) (by decide +kernel)

lemma p_126 : P 512000 47203637 :=
  chunk_sound (q := 1024) (s := 715) (t := 80) (v := 13) A724_dvd (by norm_num) p_125
    (by decide +kernel) (l :=
    [(12, 379808)])
    (by decide +kernel) (by decide +kernel)

lemma p_127 : P 516096 47567891 :=
  chunk_sound (q := 1024) (s := 718) (t := 80) (v := 13) A724_dvd (by norm_num) p_126
    (by decide +kernel) (l :=
    [(12, 364254)])
    (by decide +kernel) (by decide +kernel)

lemma p_128 : P 520192 47966378 :=
  chunk_sound (q := 1024) (s := 721) (t := 80) (v := 13) A724_dvd (by norm_num) p_127
    (by decide +kernel) (l :=
    [(12, 398487)])
    (by decide +kernel) (by decide +kernel)

lemma p_129 : P 524288 48351735 :=
  chunk_sound (q := 1024) (s := 724) (t := 80) (v := 13) A724_dvd (by norm_num) p_128
    (by decide +kernel) (l :=
    [(12, 385357)])
    (by decide +kernel) (by decide +kernel)

/-- `ψ(n) ≤ 1.03883 n` for `n ≤ 524288`. -/
theorem psi_finite : ∀ n ≤ 524288, Chebyshev.psi (n : ℕ) ≤ 1.03883 * n := p_129.1

end PsiFinite

end Matveev
