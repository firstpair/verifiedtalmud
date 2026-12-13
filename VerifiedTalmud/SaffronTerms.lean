import VerifiedTalmud.Catalog

namespace Talmud.SaffronTerms
open Catalog

/- SOURCE: Avodah Zarah 22a:3–7.
MODELING: The first account of Rava and the saffron growers only. Model a proposed weekday exchange against Sabbaths, with prior terms strictly earlier than joint work. Geviha gives a different incident. -/

def allowed (p : Person) (terms start : Nat) := p=rava ∧ terms<start

theorem delay (a s : Nat) : allowed rava a (s+1) ∧ ¬allowed rava a s ↔ a=s := by
  unfold allowed at *
  grind

theorem late (a s n : Nat) (h : s ≤ a) : ¬allowed rava (a+n) s := by
  unfold allowed at *
  grind

end Talmud.SaffronTerms
