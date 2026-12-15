import VerifiedTalmud.Catalog
/-! 45b:19. The school of Rabbi Yishmael compares the priest’s return with his coming. Compare the actual inflected forms. Assume a rule depends only on membership in the visit class for these two verses. -/
namespace Talmud.TheTwoVerbsOfThePriestlyVisit
open Catalog

def words : List String := ["מאי", "נפקא", "מינה", "התנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "ובא", "הכהן", "זהו", "שיבה", "זהו", "ביאה"]

abbrev visit (w : String) := w == "ושב" || w == "ובא"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 4 = ["ושב", "הכהן", "ובא", "הכהן"]) ∧
    (("ושב" : String) ≠ "ובא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (rule : Bool → Prop) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 4 = ["זהו", "שיבה", "זהו", "ביאה"]) ∧
    (rule (visit "ושב") = rule (visit "ובא")) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheTwoVerbsOfThePriestlyVisit
