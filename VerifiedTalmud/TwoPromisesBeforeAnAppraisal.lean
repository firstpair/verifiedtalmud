import VerifiedTalmud.Catalog
/-! 19b:19. Rava’s previous question considered appreciation since a prior appraisal. Here none has occurred. Distinguish sharing one appraisal from requiring one per promise without settling the issue. One appraisal is applied twice in the first model. Two assessments are added in the second. Two promises remain under either procedure. -/
namespace Talmud.TwoPromisesBeforeAnAppraisal
open Catalog

def words : List String := ["אמר", "דמי", "עלי", "ולא", "אמדוהו", "וחזר", "ואמר", "דמי", "עלי", "מהו", "הכא", "ודאי"]
def context19bp17 : List String := ["בעי", "רבא", "אמדוהו", "אומד", "של", "נזקין", "ואמר", "דמי", "עלי", "מהו", "מי", "אמר", "הא", "אמדוהו", "חדא", "זימנא", "או", "דילמא", "שאני", "אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא"]
def context19bp18 : List String := ["אם", "תמצא", "לומר", "שאני", "אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא", "אמר", "דמי", "עלי", "ואמדוהו", "וחזר", "ואמר", "דמי", "עלי", "מהו", "הכא", "ודאי", "אמדוהו", "בי", "עשרה", "או", "דילמא", "שבח", "ביני", "וביני"]
def context20ap1 : List String := ["בחד", "זימנא", "אמדינן", "ליה", "או", "דלמא", "כיון", "דבזה", "אחר", "זה", "נדר", "תרי", "זימני", "אמדינן", "ליה"]


def hearings (separate : Bool) : Nat := if separate then 2 else 1
def pledge (separate : Bool) (a b : Nat) := a + (if separate then b else a)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context19bp17.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem numberOfHearings (separate : Bool) :
    (inPassage «rava» = true ∧
     (context19bp18.drop 24).take 5 = ["או", "דילמא", "שבח", "ביני", "וביני"] ∧
     (words.drop 0).take 9 = ["אמר", "דמי", "עלי", "ולא", "אמדוהו", "וחזר", "ואמר", "דמי", "עלי"]) ∧
    ((hearings separate = 2 ↔ separate = true) ∧ hearings false = 1) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> decide

theorem sameAmount (a b : Nat) :
    (inPassage «rava» = true ∧
     (context20ap1.drop 0).take 15 = ["בחד", "זימנא", "אמדינן", "ליה", "או", "דלמא", "כיון", "דבזה", "אחר", "זה", "נדר", "תרי", "זימני", "אמדינן", "ליה"] ∧
     (words.drop 3).take 7 = ["ולא", "אמדוהו", "וחזר", "ואמר", "דמי", "עלי", "מהו"]) ∧
    (pledge false a b = pledge true a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [pledge]

end Talmud.TwoPromisesBeforeAnAppraisal
