import VerifiedTalmud.Catalog
/-! 12b:5–6. Rav Yehuda transmits Rav’s permission to defer a fast. Model the first response of Shmuel as conditioned on ability and the alternative response as preserving a vow-like debt. The two tests diverge exactly in the absence of ability. On the version allowing discharge on a later day, shifting one outstanding fast to a later date preserves the total of completed and outstanding days, provided a day was actually due. -/
namespace Talmud.YehudaAndTheTwoVersionsOfAFast
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "לוה", "אדם", "תעניתו", "ופורע", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "וכי", "נדר", "קבל", "עליה", "דלא", "סגי", "דלא", "משלם", "לצעורי", "נפשיה", "קביל", "עליה", "אי", "מצי", "מצער", "נפשיה", "אי", "לא", "מצי", "לא", "מצער", "נפשיה"]
def paragraph6 : List String := ["איכא", "דאמרי", "אמר", "רב", "יהודה", "אמר", "רב", "לוה", "אדם", "תעניתו", "ופורע", "כי", "אמריתה", "קמיה", "דשמואל", "אמר", "לי", "פשיטא", "לא", "יהא", "אלא", "נדר", "נדר", "מי", "לא", "מצי", "בעי", "לשלומי", "ומיזל", "למחר", "וליומא", "אחרינא"]

def words : List String := paragraph5 ++ paragraph6
def afterDebt (vow able : Bool) := vow || able

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["דשמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["לוה", "אדם", "תעניתו", "ופורע"] ∧
     (words.drop 27).take 10 = ["אי", "מצי", "מצער", "נפשיה", "אי", "לא", "מצי", "לא", "מצער", "נפשיה"] ∧
     (words.drop 55).take 4 = ["לא", "יהא", "אלא", "נדר"]) ∧
    (afterDebt true a ≠ afterDebt false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (done due : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["לוה", "אדם", "תעניתו", "ופורע"] ∧
     (words.drop 66).take 3 = ["למחר", "וליומא", "אחרינא"]) ∧
    (0 < due → done + due = (done+1) + (due-1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YehudaAndTheTwoVersionsOfAFast
