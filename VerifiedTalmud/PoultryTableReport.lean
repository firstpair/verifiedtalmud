import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 104b:9. Rabbi Yose reports two schools agreeing on eating and differing over placing poultry and cheese on the table.
MODEL: The school flag represents Beit Shammai versus Beit Hillel. Neither is treated as an individual.
-/
namespace Talmud.PoultryTableReport
open Catalog

def test (v : Person) (shammai placing eating : Prop) := v=«rabbi-yose-b-chalafta» ∧ (placing ↔ shammai) ∧ ¬eating

theorem diagnosis (p e : Prop) :
    (test «rabbi-yose-b-chalafta» True p e ∨ test «rabbi-yose-b-chalafta» False p e) ↔ ¬e := by
  simp [test] at * <;> grind

theorem unique (a b p e : Prop) (h : test «rabbi-yose-b-chalafta» a p e) (k : test «rabbi-yose-b-chalafta» b p e) :
    a ↔ b := by
  simp [test] at * <;> grind

end Talmud.PoultryTableReport
