import VerifiedTalmud.Catalog
/-! 30a:1–2. The oath applies only to those fit to testify. The first flag marks a man, the second fitness to testify. Flags: Rabbi Meir’s view, an oath from one’s own mouth, a denial in court. Rabbi Meir makes one’s own oath binding anywhere; the Sages require denial in court in both cases. -/
namespace Talmud.TestimonyOathOnlyForMenFitToTestify
open Catalog

def paragraph1 : List String := ["מתני׳", "שבועת", "העדות", "נוהגת", "באנשים", "ולא", "בנשים", "ברחוקין", "ולא", "בקרובין", "בכשרין", "ולא", "בפסולין", "ואינה", "נוהגת", "אלא", "בראוין", "להעיד"]
def paragraph2 : List String := ["בפני", "בית", "דין", "ושלא", "בפני", "ב\"ד", "מפי", "עצמו", "ומפי", "אחרים", "אין", "חייבין", "עד", "שיכפרו", "בהן", "בב\"ד", "דברי", "ר'", "מאיר", "וחכמים", "אומרים", "בין", "מפי", "עצמו", "ובין", "מפי", "אחרים", "אינן", "חייבין", "עד", "שיכפרו", "בהן", "בב\"ד"]

def words : List String := paragraph1 ++ paragraph2
abbrev oathApplies (isMan fitToTestify : Bool) := isMan && fitToTestify
abbrev liable (meirView ownMouth deniedInCourt : Bool) := deniedInCourt || (meirView && ownMouth)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 36).take 1 = ["מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["באנשים", "ולא", "בנשים"]) ∧
    (oathApplies false f = false ∧ oathApplies true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 10 = ["וחכמים", "אומרים", "בין", "מפי", "עצמו", "ובין", "מפי", "אחרים", "אינן", "חייבין"]) ∧
    (liable false o false = false ∧ liable true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TestimonyOathOnlyForMenFitToTestify
