import VerifiedTalmud.Catalog
/-! 150a:3–4. The first flag marks waiting in order to hire workers, the second waiting in order to guard and bring fruit by hand. Abba Shaul’s rule: whatever one may say, one may wait for. The first flag marks asking a gentile, the second the rabbinic prohibition on telling a gentile to work. Rav Pappa reads the mishna’s fellow as a gentile; Rav Ashi notes that the request is already a rabbinic prohibition. -/
namespace Talmud.WaitingAtTheBoundaryAndTheGentileFriend
open Catalog

def paragraph3 : List String := ["מתני׳", "לא", "ישכור", "אדם", "פועלים", "בשבת", "ולא", "יאמר", "אדם", "לחבירו", "לשכור", "לו", "פועלים", "אין", "מחשיכין", "על", "התחום", "לשכור", "לו", "פועלים", "ולהביא", "פירות", "אבל", "מחשיך", "הוא", "לשמור", "ומביא", "פירות", "בידו", "כלל", "אמר", "אבא", "שאול", "כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "להחשיך", "עליו:"]
def paragraph4 : List String := ["גמ׳", "(פשיטא)", "מ\"ש", "הוא", "ומ\"ש", "חבירו", "אמר", "רב", "פפא", "חבר", "נכרי", "מתקיף", "לה", "רב", "אשי", "אמירה", "לנכרי", "שבות"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayWait (toHire toGuard : Bool) : Bool := toGuard && !toHire
abbrev askForbidden (toGentile shevut : Bool) : Bool := !toGentile || shevut

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 30).take 3 = ["אמר", "אבא", "שאול"]) else
  if p = «rav-pappa» then decide ((words.drop 48).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 54).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 7 = ["אבל", "מחשיך", "הוא", "לשמור", "ומביא", "פירות", "בידו"]) ∧
    (mayWait false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 56).take 3 = ["אמירה", "לנכרי", "שבות"]) ∧
    (askForbidden true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WaitingAtTheBoundaryAndTheGentileFriend
