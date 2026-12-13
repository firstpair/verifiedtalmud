import VerifiedTalmud.Catalog
/-! 10b:8. On Rav’s temporal reading reported by Rav Ḥama bar Gurya, comparing two settlements at the same date reverses the ordering of their founding dates. Taking the passage’s fifty-one and fifty-two as ages at a common endpoint places the founding of the younger town one year later. -/
namespace Talmud.TheYoungerTownInShabbat
open Catalog

def words : List String := ["ואמר", "רבא", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "לעולם", "יחזר", "אדם", "וישב", "בעיר", "שישיבתה", "קרובה", "שמתוך", "שישיבתה", "קרובה", "עונותיה", "מועטין", "שנאמר", "(בראשית", "יט,", "כ)", "הנה", "נא", "העיר", "הזאת", "קרובה", "לנוס", "שמה", "והיא", "מצער", "מאי", "קרובה", "אילימא", "קרובה", "דמיקרבא", "וזוטא", "והא", "קא", "חזו", "לה", "אלא", "מתוך", "שישיבתה", "קרובה", "עונותיה", "מוצערין", "א\"ר", "אבין", "מאי", "קרא", "דכתיב", "(בראשית", "יט,", "כ)", "אמלטה", "נא", "שמה", "נ\"א", "בגימטריא", "נ'", "וחד", "הוי", "ושל", "סדום", "נ'", "וב'", "ושלותה"]

def age (endYear founded : Nat) := endYear - founded

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 5).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  false

theorem textualCase (x y e : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 17).take 6 = ["קרובה", "שמתוך", "שישיבתה", "קרובה", "עונותיה", "מועטין"] ∧
     (words.drop 64).take 1 = ["בגימטריא"]) ∧
    (x ≤ e → y ≤ e → (age e x < age e y ↔ y < x)) := by
  refine ⟨by decide, ?_⟩
  unfold age
  omega

theorem consequence (e x y : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 63).take 2 = ["נ\"א", "בגימטריא"] ∧
     (words.drop 66).take 1 = ["וחד"]) ∧
    (age e x = 51 → age e y = 52 → x = y+1) := by
  refine ⟨by decide, ?_⟩
  unfold age
  omega

end Talmud.TheYoungerTownInShabbat
