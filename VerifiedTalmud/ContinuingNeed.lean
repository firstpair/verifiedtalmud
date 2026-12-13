import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 24a:2-10. Rava explains compatibility with Judah through continuing need. An alternative report gives that explanation to Ḥisda.
MODEL: Test the husband’s obligation only. Separate Judah’s underlying undertaking from any remaining need after annulment.
-/
namespace Talmud.ContinuingNeed
open Catalog

def liable (reader : Person) (undertaking need : Prop) :=
  undertaking ∧ (reader=«rava» → need)

theorem gap (u n : Prop) :
    u ∧ ¬liable «rava» u n ↔ u ∧ ¬n := by
  simp [liable] <;> grind

theorem identification (n : Prop) :
    (∀ u, liable «rava» u n ↔ u) ↔ n := by
  constructor
  · intro h; simpa [liable] using h True
  · intro h u; simp [liable,h]

end Talmud.ContinuingNeed
