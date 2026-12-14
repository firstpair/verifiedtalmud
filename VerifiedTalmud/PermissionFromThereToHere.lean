import VerifiedTalmud.Catalog
/-! 5a:7–8. The flags mark that he erred and that the litigants had accepted him. He names himself, his father, Rav, Rabbi Ḥiyya and Rabbi. His father is not named in the passage and is not linked. -/
namespace Talmud.PermissionFromThereToHere
open Catalog

def paragraph7 : List String := ["מהתם", "להכא", "מאי", "ת\"ש", "דרבה", "בר", "חנה", "דן", "דינא", "וטעה", "אתא", "לקמיה", "דרבי", "חייא", "א\"ל", "אי", "קיבלוך", "עלייהו", "לא", "תשלם", "ואי", "לא", "זיל", "שלים", "והא", "רבה", "בר", "חנה", "רשותא", "הוה", "נקיט", "ש\"מ", "מהתם", "להכא", "לא", "מהני", "ש\"מ"]
def paragraph8 : List String := ["ולא", "מהני", "והא", "רבה", "בר", "רב", "הונא", "כי", "הוה", "מינצי", "בהדי", "דבי", "ריש", "גלותא", "אמר", "לאו", "מינייכו", "נקיטנא", "רשותא", "נקיטנא", "רשותא", "מאבא", "מרי", "ואבא", "מרי", "מרב", "ורב", "מר'", "חייא", "ור'", "חייא", "מרבי", "במילתא", "דעלמא", "הוא", "דאוקים", "להו"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustPay (erred accepted : Bool) := erred && !accepted
abbrev chain : List String := ["רבה בר רב הונא", "אבא מרי", "רב", "רבי חייא", "רבי"]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-hanah» then decide ((words.drop 4).take 3 = ["דרבה", "בר", "חנה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 3 = ["לקמיה", "דרבי", "חייא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 40).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 61).take 2 = ["מרי", "מרב"]) else
  if p = «rabi» then decide ((words.drop 67).take 2 = ["חייא", "מרבי"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 9 = ["אי", "קיבלוך", "עלייהו", "לא", "תשלם", "ואי", "לא", "זיל", "שלים"]) ∧
    (mustPay e a = true ↔ (e = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 56).take 7 = ["נקיטנא", "רשותא", "מאבא", "מרי", "ואבא", "מרי", "מרב"]) ∧
    (chain.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermissionFromThereToHere
