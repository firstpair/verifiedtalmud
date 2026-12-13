import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 19a:12-16. Ulla narrows the dispute to obligatory burnt offerings for purposes of offering. The unamended report of Rabbi Shimon ben Elazar adds voluntary peace offerings.
MODEL: Track disagreement about bringing, excluding hand placement. The proposed emendation removes the extra case.
-/
namespace Talmud.FestivalBaraita
open Catalog

def test (v : Person) (holiday burnt : Prop) := (holiday ∧ burnt) ∨ (v=«rabbi-shimon-b-elazar» ∧ ¬holiday ∧ ¬burnt)

theorem conflict (h b : Prop) :
    (test «rabbi-shimon-b-elazar» h b ∧ ¬test «ulla» h b) ↔ ¬h ∧ ¬b := by
  simp [test,«ulla»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem repair (h b : Prop) :
    test «ulla» h b ↔ test «rabbi-shimon-b-elazar» h b ∧ (h ∨ b) := by
  simp [test,«ulla»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.FestivalBaraita
