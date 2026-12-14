import VerifiedTalmud.Catalog
/-! 13a:17–18. Ranks: priest 0, Levite 1, Israelite 2, mamzer 3, Gibeonite 4, convert 5, freed slave 6. The order holds when all are equal, but a mamzer who is a Torah scholar precedes a High Priest who is ignorant. Of the sons of Amram, Aaron and Moses, Aaron alone was separated to be sanctified as most holy. -/
namespace Talmud.MamzerScholarBeforeIgnorantPriest
open Catalog

def paragraph17 : List String := ["מתני׳", "כהן", "קודם", "ללוי", "לוי", "לישראל", "ישראל", "לממזר", "וממזר", "לנתין", "ונתין", "לגר", "וגר", "לעבד", "משוחרר", "אימתי", "בזמן", "שכולם", "שוים", "אבל", "אם", "היה", "ממזר", "תלמיד", "חכם", "וכהן", "גדול", "עם", "הארץ", "ממזר", "תלמיד", "חכם", "קודם", "לכהן", "גדול", "עם", "הארץ:"]
def paragraph18 : List String := ["גמ׳", "כהן", "קודם", "ללוי", "שנאמר", "(דברי", "הימים", "א", "כג,", "יג)", "(ובני)", "[בני]", "עמרם", "אהרן", "ומשה", "ויבדל", "אהרן", "(להקריב)", "[להקדישו]", "קדש", "(הקדשים)", "[קדשים]", "לוי", "קודם", "לישראל", "שנאמר", "(דברים", "י,", "ח)", "בעת", "ההיא", "הבדיל", "ה'", "את", "שבט", "הלוי", "(מתוך)", "וגו'"]

def words : List String := paragraph17 ++ paragraph18
abbrev precedes (a b : Nat) (scholarA ignorantB : Bool) : Bool := (scholarA && ignorantB) || decide (a < b)
abbrev setApart (p : Person) : Bool := p = «aaron»

def inPassage (p : Person) : Bool :=
  if p = «amram» then decide ((words.drop 49).take 1 = ["עמרם"]) else
  if p = «aaron» then decide ((words.drop 52).take 2 = ["ויבדל", "אהרן"]) else
  if p = «moses» then decide ((words.drop 50).take 2 = ["אהרן", "ומשה"]) else
  false

theorem textualCase  :
    (inPassage «amram» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 29).take 6 = ["ממזר", "תלמיד", "חכם", "קודם", "לכהן", "גדול"]) ∧
    (precedes 3 0 true true = true ∧ precedes 1 0 false false = false ∧ precedes 0 1 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amram» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 52).take 2 = ["ויבדל", "אהרן"]) ∧
    (setApart «aaron» = true ∧ setApart «moses» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MamzerScholarBeforeIgnorantPriest
