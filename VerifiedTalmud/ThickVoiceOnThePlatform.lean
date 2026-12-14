import VerifiedTalmud.Catalog
/-! 24b:10–11. Their people interchange the letters alef and ayin. He states it as a condition contrary to fact: a Levite with a thick voice. -/
namespace Talmud.ThickVoiceOnThePlatform
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אסי", "חיפני", "(ובשיני)", "לא", "ישא", "את", "כפיו", "תניא", "נמי", "הכי", "אין", "מורידין", "לפני", "התיבה", "לא", "אנשי", "בית", "שאן", "ולא", "אנשי", "בית", "חיפה", "ולא", "אנשי", "טבעונין", "מפני", "שקורין", "לאלפין", "עיינין", "ולעיינין", "אלפין"]
def paragraph11 : List String := ["אמר", "ליה", "רבי", "חייא", "לר'", "שמעון", "בר", "רבי", "אלמלי", "אתה", "לוי", "פסול", "אתה", "מן", "הדוכן", "משום", "דעבי", "קלך", "אתא", "אמר", "ליה", "לאבוה", "אמר", "ליה", "זיל", "אימא", "ליה", "כשאתה", "מגיע", "אצל", "(ישעיהו", "ח,", "יז)", "וחכיתי", "לה'", "לא", "נמצאת", "מחרף", "ומגדף"]

def words : List String := paragraph10 ++ paragraph11
abbrev unfitForPlatform (levite thickVoice : Bool) := levite && thickVoice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 35).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 38).take 3 = ["שמעון", "בר", "רבי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 16).take 11 = ["לא", "אנשי", "בית", "שאן", "ולא", "אנשי", "בית", "חיפה", "ולא", "אנשי", "טבעונין"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 41).take 10 = ["אלמלי", "אתה", "לוי", "פסול", "אתה", "מן", "הדוכן", "משום", "דעבי", "קלך"]) ∧
    (unfitForPlatform l t = true ↔ l = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.ThickVoiceOnThePlatform
