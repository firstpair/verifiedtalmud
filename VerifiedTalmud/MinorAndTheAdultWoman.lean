import VerifiedTalmud.Catalog
/-! 11b:3–4. Rav Yehuda reports Rav and adds what Shmuel answered when he repeated it before him. The first flag marks Rav’s view, the second that the cause was flesh. Rav gives her that status; Shmuel denies it where the cause is flesh. -/
namespace Talmud.MinorAndTheAdultWoman
open Catalog

def paragraph3 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "קטן", "הבא", "על", "הגדולה", "עשאה", "מוכת", "עץ", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "אין", "מוכת", "עץ", "בבשר"]
def paragraph4 : List String := ["איכא", "דמתני", "לה", "להא", "שמעתא", "באפי", "נפשה", "קטן", "הבא", "על", "הגדולה", "רב", "אמר", "עשאה", "מוכת", "עץ", "ושמואל", "אמר", "אין", "מוכת", "עץ", "בבשר"]

def words : List String := paragraph3 ++ paragraph4
abbrev reportedBy (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none
abbrev woodStatus (followsRav byFlesh : Bool) := followsRav || !byFlesh

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 33).take 3 = ["רב", "אמר", "עשאה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 38).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 12 = ["אמר", "רב", "יהודה", "אמר", "רב", "קטן", "הבא", "על", "הגדולה", "עשאה", "מוכת", "עץ"]) ∧
    (reportedBy «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 11 = ["רב", "אמר", "עשאה", "מוכת", "עץ", "ושמואל", "אמר", "אין", "מוכת", "עץ", "בבשר"]) ∧
    (woodStatus true f = true ∧ (woodStatus false f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MinorAndTheAdultWoman
