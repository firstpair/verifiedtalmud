import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 34a:8. Zevid on lees and Haviva son of Rava on jugs each give twelve months.
MODEL: Separate starting times measured in completed months. Test only the waiting period.
-/
namespace Talmud.ConcurrentAging
open Catalog

def ready (v : Person) (lees jug now : Nat) :=
  (if v = «rav-zevid» then lees else jug) + 12 ≤ now

theorem pair (a b n : Nat) :
    (ready «rav-zevid» a b n ∧ ready «rav-haviva-b-rava» a b n) ↔
      max a b + 12 ≤ n := by
  simp [ready, «rav-zevid», «rav-haviva-b-rava»]; omega

theorem identifies (a b : Nat) :
    (∀ n, ready «rav-zevid» a b n ↔ ready «rav-haviva-b-rava» a b n) ↔ a=b := by
  simp [ready, «rav-zevid», «rav-haviva-b-rava»]
  constructor
  · intro h; have p := h (a+12); have q := h (b+12); omega
  · intro h; simp [h]

end Talmud.ConcurrentAging
