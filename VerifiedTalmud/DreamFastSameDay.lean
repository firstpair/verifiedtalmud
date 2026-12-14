import VerifiedTalmud.Catalog
/-! 12b:7–8. A true flag marks a fast for a bad dream, which the guest says cannot be postponed. Count the dream fast and the fast that atones for fasting on the Sabbath. -/
namespace Talmud.DreamFastSameDay
open Catalog

def paragraph7 : List String := ["רב", "יהושע", "בריה", "דרב", "אידי", "איקלע", "לבי", "רב", "אסי", "עבדו", "ליה", "עגלא", "תילתא", "אמרו", "ליה", "ליטעום", "מר", "מידי", "א\"ל", "בתעניתא", "יתיבנא", "אמרו", "ליה", "ולוזיף", "מר", "וליפרע", "לא", "סבר", "מר", "להא", "דאמר", "רב", "יהודה", "אמר", "רב", "לוה", "אדם", "תעניתו", "ופורע", "אמר", "להו", "תענית", "חלום", "הוא"]
def paragraph8 : List String := ["ואמר", "רבה", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "יפה", "תענית", "לחלום", "כאש", "לנעורת", "(אמר)", "רב", "חסדא", "ובו", "ביום", "ואמר", "רב", "יוסף", "ואפילו", "בשבת", "מאי", "תקנתיה", "ליתיב", "תעניתא", "לתעניתא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayDefer (dreamFast : Bool) := !dreamFast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-idi» then decide ((words.drop 1).take 4 = ["יהושע", "בריה", "דרב", "אידי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 33).take 2 = ["אמר", "רב"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 50).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav-chisda» then decide ((words.drop 62).take 1 = ["חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 67).take 1 = ["יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-idi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 35).take 4 = ["לוה", "אדם", "תעניתו", "ופורע"] ∧
     (words.drop 41).take 3 = ["תענית", "חלום", "הוא"]) ∧
    (mayDefer d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d r : Nat) :
    (inPassage «rabbi-yehoshua-b-idi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 72).take 3 = ["ליתיב", "תעניתא", "לתעניתא:"]) ∧
    (d = 1 → r = 1 → d + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DreamFastSameDay
