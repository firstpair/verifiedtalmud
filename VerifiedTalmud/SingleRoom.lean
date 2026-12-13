import VerifiedTalmud.Catalog

namespace Talmud.SingleRoom
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:10:1–2.
MODELING: Take the small-room qualification of Tanhum bar Hiyya in the name of Eleazar son of Yose with the immediately preceding local practice of sales. Compare only a dwelling in otherwise lease-permitting places. Exclude bathhouses and the open question on subdivisions. -/

def allowed (sourceId : Person) (saleCustom : Prop) (rooms total : Nat) :=
  sourceId=«rabbi-elazar-b-yose» ∧ saleCustom ∧ 0<rooms ∧ rooms≤total

theorem single (n : Nat) (_h : 0<n) (c : Prop) : allowed «rabbi-elazar-b-yose» c 1 n ↔ allowed «rabbi-elazar-b-yose» c n n := by
  unfold allowed at *
  grind

theorem proper (n : Nat) (c : Prop) : (∃ k, allowed «rabbi-elazar-b-yose» c k n ∧ k<n) ↔ c ∧ 2≤n := by
  unfold allowed
  constructor
  · rintro ⟨k,h⟩; grind
  · intro h; exact ⟨1,by grind⟩

end Talmud.SingleRoom
