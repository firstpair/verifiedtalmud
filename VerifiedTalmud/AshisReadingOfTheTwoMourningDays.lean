import VerifiedTalmud.Catalog
/-! 100b:8. Rav Ashi proposes the same immersion and evening conditions for the day of hearing the news and that of gathering bones. At a common time, outcomes can differ only in the evening and exactly when immersion differs. The next paragraph rejects his reading. Within Rav Ashi’s proposed reading, reaching evening changes eligibility precisely for someone who immersed. This is a consequence of the proposal under discussion. -/
namespace Talmud.AshisReadingOfTheTwoMourningDays
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מאי", "אחד", "זה", "ואחד", "זה", "ה\"ק", "אחד", "יום", "שמועה", "ואחד", "יום", "ליקוט", "טובל", "ואוכל", "בקדשים", "לערב"]

def licensed (immersed evening : Bool) := immersed && evening

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (i j t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["אחד", "יום", "שמועה", "ואחד", "יום", "ליקוט"] ∧
     (words.drop 15).take 4 = ["טובל", "ואוכל", "בקדשים", "לערב"]) ∧
    (licensed i t ≠ licensed j t ↔ t = true ∧ i ≠ j) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> cases t <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 4 = ["טובל", "ואוכל", "בקדשים", "לערב"]) ∧
    (licensed i true ≠ licensed i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AshisReadingOfTheTwoMourningDays
