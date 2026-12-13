import VerifiedTalmud.Catalog

namespace Talmud.EtrogCapacity
open Catalog
set_option autoImplicit false

def size (p : Person) (h c : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ 2*h≤c) ∨ (p=«rabbi-yose-b-chalafta» ∧ h≤2*c)

theorem inclusion (h c : Nat) (x : size «rabbi-yehudah-b-ilai» h c) : size «rabbi-yose-b-chalafta» h c ∧ h≤c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold size at *
  grind

theorem gap (h c : Nat) : (size «rabbi-yose-b-chalafta» h c ∧ ¬size «rabbi-yehudah-b-ilai» h c) ↔ c<2*h ∧ h≤2*c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold size at *
  grind

end Talmud.EtrogCapacity
