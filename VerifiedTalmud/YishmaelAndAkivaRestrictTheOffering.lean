import VerifiedTalmud.Catalog
/-! 17b:17. Index each reported reading by its quoted words. One uses the single restrictive particle, the other the two-word clause about the guilt offering. The last word of Akiva’s citation opens the ensuing contrast of the offering with its substitute. The particle attributed to Yishmael does not. -/
namespace Talmud.YishmaelAndAkivaRestrictTheOffering
open Catalog

def words : List String := ["יכול", "כל", "קדשים", "כן", "ת\"ל", "רק", "דברי", "רבי", "ישמעאל", "ר\"ע", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "אשם", "הוא", "(אשם", "אשם", "לה')", "הוא", "קרב", "ואין", "תמורתו", "קריבה"]

def warrant (p : Person) := if p = «rabbi-yishmael-b-elisha» then (words.drop 5).take 1 else if p = «rabbi-akiva» then (words.drop 16).take 2 else []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["יכול", "כל", "קדשים", "כן"] ∧
     (words.drop 4).take 2 = ["ת\"ל", "רק"] ∧
     (words.drop 11).take 2 = ["אינו", "צריך"] ∧
     (words.drop 16).take 2 = ["אשם", "הוא"]) ∧
    ((warrant «rabbi-yishmael-b-elisha»).length = 1 ∧ (warrant «rabbi-akiva»).length = 2 ∧ warrant «rabbi-yishmael-b-elisha» ≠ warrant «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 3 = ["הרי", "הוא", "אומר"] ∧
     (words.drop 21).take 5 = ["הוא", "קרב", "ואין", "תמורתו", "קריבה"]) ∧
    (p = «rabbi-yishmael-b-elisha» ∨ p = «rabbi-akiva» → ((warrant p).getLast? = ((words.drop 21).take 2).head? ↔ p = «rabbi-akiva»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.YishmaelAndAkivaRestrictTheOffering
