import VerifiedTalmud.Catalog
/-! 3b:11. Rabbi Yehuda ben Beteira’s question turns on the fat tail being reserved for the altar. A request cannot make that portion available to a diner. With a request in place the altar designation alone distinguishes the two cases in this model of allocation. -/
namespace Talmud.TheFatTailQuestion
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "יהודה", "בן", "בתירא", "מי", "קא", "ספו", "לך", "מאליה", "אמר", "ליה", "לא", "כי", "סלקת", "להתם", "אימא", "להו", "ספו", "לי", "מאליה", "כי", "סליק", "אמר", "להו", "מאליה", "ספו", "לי", "אמרו", "ליה", "אליה", "לגבוה", "סלקא"]

def available (forAltar requested : Bool) := requested && !forAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 2).take 4 = ["רבי", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 6).take 5 = ["מי", "קא", "ספו", "לך", "מאליה"] ∧
     (words.drop 31).take 3 = ["אליה", "לגבוה", "סלקא"]) ∧
    (available true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 17).take 5 = ["אימא", "להו", "ספו", "לי", "מאליה"]) ∧
    (available a true = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheFatTailQuestion
