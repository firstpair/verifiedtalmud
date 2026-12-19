import VerifiedTalmud.Catalog
/-! 15b:15–17. Rabbi Ḥiyya and Rabbi Shimon son of Rabbi disagree without assignment of the two views. Even in single file the first could establish prior sanctification only if one offering sufficed. Then neither layout provides prior sanctification. Rabbi Yoḥanan’s answer continues on 16a:1, attributing the distinction between eating and burning to prophetic direction. -/
namespace Talmud.OrderOfTheTwoThankOfferings
open Catalog

def paragraph15 : List String := ["תנן", "הפנימית", "נאכלת", "והחיצונה", "נשרפת", "בשלמא", "למאן", "דאמר", "זו", "אחר", "זו", "אמטו", "להכי", "פנימית", "נאכלת", "משום", "דאתיא", "חיצונה", "קמה", "וקדשה", "לה", "אלא", "למאן", "דאמר", "זו", "כנגד", "זו", "תרוייהו", "בהדי", "הדדי", "קא", "מיקדשי"]
def paragraph16 : List String := ["וליטעמיך", "למאן", "דאמר", "זו", "אחר", "זו", "חדא", "מי", "מיקדשא", "הא", "כל", "שלא", "נעשית", "בכל", "אלו", "תנן", "ואפי'", "למ\"ד", "באחת", "מכל", "אלו", "הני", "תרוייהו", "חדא", "מצוה", "היא"]
def paragraph17 : List String := ["אלא", "א\"ר", "יוחנן"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
def context15bp14 : List String := ["כיצד", "מהלכות", "רבי", "חייא", "ורבי", "שמעון", "ברבי", "חד", "אמר", "זו", "כנגד", "זו", "וחד", "אמר", "זו", "אחר", "זו", "מאן", "דאמר", "זו", "כנגד", "זו", "הפנימית", "הך", "דמקרבא", "לחומה", "מאן", "דאמר", "זו", "אחר", "זו", "הפנימית", "הך", "דמקרבא", "לב\"ד"]
def context15bp17 : List String := ["אלא", "א\"ר", "יוחנן"]
def context16ap1 : List String := ["על", "פי", "נביא", "נאכלת", "ועל", "פי", "נביא", "נשרפת:"]
def prior (serial aloneSuffices : Bool) := serial && aloneSuffices
def eaten (inner propheticDirection : Bool) := inner && propheticDirection
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context15bp14.drop 2).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context15bp14.drop 4).take 3 = ["ורבי", "שמעון", "ברבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context15bp17.drop 1).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (single serial : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 1).take 4 = ["הפנימית", "נאכלת", "והחיצונה", "נשרפת"] ∧
     (words.drop 8).take 3 = ["זו", "אחר", "זו"] ∧
     (words.drop 15).take 6 = ["משום", "דאתיא", "חיצונה", "קמה", "וקדשה", "לה"] ∧
     (words.drop 24).take 8 = ["זו", "כנגד", "זו", "תרוייהו", "בהדי", "הדדי", "קא", "מיקדשי"]) ∧
    ((prior true single ≠ prior false single ↔ single = true) ∧ prior serial false = false) := by
  refine ⟨by decide, ?_⟩
  cases single <;> cases serial <;> decide

theorem consequence (serial inner : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 3 = ["חדא", "מי", "מיקדשא"] ∧
     (words.drop 53).take 5 = ["הני", "תרוייהו", "חדא", "מצוה", "היא"] ∧
     (words.drop 58).take 3 = ["אלא", "א\"ר", "יוחנן"]) ∧
    (((context16ap1.drop 0).take 8 = ["על", "פי", "נביא", "נאכלת", "ועל", "פי", "נביא", "נשרפת:"]) ∧ (prior serial false = false ∧ (eaten inner true = true ↔ inner = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases serial <;> cases inner <;> decide

end Talmud.OrderOfTheTwoThankOfferings
