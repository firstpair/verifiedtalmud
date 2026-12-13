import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 7a:10-11. The Gemara explains Rabbi Akiva’s two tithes by uncertainty within one school’s tradition.
MODEL: Test the objection’s inference to following two schools. Either independent adherence or uncertainty about a single school can produce two obligations.
-/
namespace Talmud.DualTradition
open Catalog

def test (v : Person) (both uncertain : Prop) := v=«rabbi-akiva» ∧ (both ∨ uncertain)

theorem necessary (u : Prop) :
    (∀ b, test «rabbi-akiva» b u → b) ↔ ¬u := by
  constructor
  · intro h; have k:=h False; simpa [test] using k
  · intro h b a; unfold test at a; grind

theorem observational (u : Prop) :
    (test «rabbi-akiva» True False ↔ test «rabbi-akiva» False u) ↔ u := by
  simp [test] at * <;> grind

end Talmud.DualTradition
