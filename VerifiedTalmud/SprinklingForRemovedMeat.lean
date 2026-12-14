import VerifiedTalmud.Catalog
/-! 7a:11–12. The first flag marks the disqualification the Galilean colleagues raise. The second marks acceptance of the rule reported in Rabbi Akiva’s name. Count the original sin offering and its replacement once each, as in the case put to Rabbi Shimon. -/
namespace Talmud.SprinklingForRemovedMeat
open Catalog

def paragraph11 : List String := ["תניא", "אמר", "רבי", "שמעון", "כשהלכתי", "לכפר", "פאני", "מצאני", "זקן", "אחד", "ואמר", "לי", "אומר", "היה", "ר'", "עקיבא", "זריקה", "מועלת", "ליוצא", "אמרתי", "לו", "הן", "וכשבאתי", "והרציתי", "דברים", "לפני", "חבירי", "שבגליל", "אמרו", "לי", "הלא", "פסול", "הוא", "היאך", "מרצה", "על", "הפסול"]
def paragraph12 : List String := ["וכשיצאתי", "והרציתי", "דברים", "לפני", "ר\"ע", "אמר", "לי", "בני", "אי", "אתה", "אומר", "כן", "והרי", "המפריש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ואח\"כ", "נמצאת", "הראשונה", "והרי", "שתיהן", "עומדות", "מועלין", "בשתיהן", "שחטן", "והרי", "דמן", "מונח", "בכוסות", "מועלין", "בשתיהן"]

def words : List String := paragraph11 ++ paragraph12
abbrev helps (disqualified akivaRule : Bool) := !disqualified || akivaRule

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["אמר", "רבי", "שמעון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 1 = ["עקיבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 3 = ["זריקה", "מועלת", "ליוצא"] ∧
     (words.drop 30).take 7 = ["הלא", "פסול", "הוא", "היאך", "מרצה", "על", "הפסול"]) ∧
    (helps true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 59).take 5 = ["והרי", "שתיהן", "עומדות", "מועלין", "בשתיהן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SprinklingForRemovedMeat
