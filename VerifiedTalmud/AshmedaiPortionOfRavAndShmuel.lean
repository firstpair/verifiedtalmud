import VerifiedTalmud.Catalog
/-! 68b:16–17. One said his staff and one said his cloak; either way it was all that remained. The first flag is the staff reading; the second the cloak reading. They asked whether the king summoned him, and then sent to the queens whether the king came to them. The first flag is that the queens were asked; the second that the king came to them. -/
namespace Talmud.AshmedaiPortionOfRavAndShmuel
open Catalog

def paragraph16 : List String := ["(קהלת", "ב,", "י)", "וזה", "היה", "חלקי", "מכל", "עמלי", "מאי", "וזה", "רב", "ושמואל", "חד", "אמר", "מקלו", "וחד", "אמר", "גונדו", "היה", "מחזר", "על", "הפתחים", "כל", "היכא", "דמטא", "אמר", "(קהלת", "א,", "יב)", "אני", "קהלת", "הייתי", "מלך", "על", "ישראל", "בירושלים", "כי", "מטא", "גבי", "סנהדרין", "אמרו", "רבנן", "מכדי", "שוטה", "בחדא", "מילתא", "לא", "סריך", "מאי", "האי"]
def paragraph17 : List String := ["אמרו", "ליה", "לבניהו", "קא", "בעי", "לך", "מלכא", "לגביה", "אמר", "להו", "לא", "שלחו", "להו", "למלכוותא", "קאתי", "מלכא", "לגבייכו", "שלחו", "להו", "אין", "קאתי", "שלחו", "להו", "בידקו", "בכרעיה", "שלחו", "להו", "במוקי", "קאתי"]

def words : List String := paragraph16 ++ paragraph17
abbrev portion (staff : Bool) (cloak : Bool) : Bool := staff || cloak
abbrev kingVisits (askedQueens kingComes : Bool) : Bool := askedQueens && kingComes

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["ושמואל"]) else
  if p = «beniyahu» then decide ((words.drop 52).take 1 = ["לבניהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 8).take 10 = ["מאי", "וזה", "רב", "ושמואל", "חד", "אמר", "מקלו", "וחד", "אמר", "גונדו"]) ∧
    (portion true c = true ∧ portion false true = true ∧ portion false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 50).take 8 = ["אמרו", "ליה", "לבניהו", "קא", "בעי", "לך", "מלכא", "לגביה"]) ∧
    (kingVisits true true = true ∧ kingVisits a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AshmedaiPortionOfRavAndShmuel
