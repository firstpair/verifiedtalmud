import VerifiedTalmud.Catalog
/-! 106a:16. Rabbi Yoḥanan explains Balaam’s journey as a quest for payment. In Rav’s proverb losing what one has without obtaining what one sought can never give a net gain. For a count of items rather than a valuation, even a partial acquisition improves the stock exactly when it exceeds the loss, assuming feasible transfers. -/
namespace Talmud.BalaamRewardAndCamel
open Catalog

def words : List String := ["(במדבר", "לא,", "ח)", "ואת", "מלכי", "מדין", "הרגו", "על", "חלליהם", "וגו'", "את", "בלעם", "בן", "בעור", "הרגו", "בחרב", "בלעם", "מאי", "בעי", "התם", "א\"ר", "יוחנן", "שהלך", "ליטול", "שכר", "עשרים", "וארבעה", "אלף", "[שהפיל", "מישראל]", "אמר", "מר", "זוטרא", "בר", "טוביה", "אמר", "רב", "היינו", "דאמרי", "אינשי", "גמלא", "אזלא", "למיבעי", "קרני", "אודני", "דהוו", "ליה", "גזיזן", "מיניה"]

def gain (before wanted obtained lost : Nat) := obtained ≤ wanted ∧ lost ≤ before ∧ before < before - lost + obtained

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 11).take 1 = ["בלעם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 35).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (initial ambition loss : Nat) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 12 = ["בלעם", "מאי", "בעי", "התם", "א\"ר", "יוחנן", "שהלך", "ליטול", "שכר", "עשרים", "וארבעה", "אלף"] ∧
     (words.drop 40).take 9 = ["גמלא", "אזלא", "למיבעי", "קרני", "אודני", "דהוו", "ליה", "גזיזן", "מיניה"]) ∧
    (¬ gain initial ambition 0 loss) := by
  refine ⟨by decide, ?_⟩
  unfold gain
  omega

theorem consequence (initial wanted taken loss : Nat) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 9 = ["גמלא", "אזלא", "למיבעי", "קרני", "אודני", "דהוו", "ליה", "גזיזן", "מיניה"]) ∧
    (taken ≤ wanted → loss ≤ initial → (gain initial wanted taken loss ↔ loss < taken)) := by
  refine ⟨by decide, ?_⟩
  unfold gain
  omega

end Talmud.BalaamRewardAndCamel
