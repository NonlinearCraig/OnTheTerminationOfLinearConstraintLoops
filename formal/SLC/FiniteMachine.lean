import SLC.Machine
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace SLC.Machine

deriving instance Fintype for Cmd

deriving instance Fintype for Label

end SLC.Machine
