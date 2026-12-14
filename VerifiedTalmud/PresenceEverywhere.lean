import VerifiedTalmud.Catalog
/-! 25a:8–9. A true flag marks a heavenly messenger, who reports from the place he reached. A true flag records that the verse says “toward him” and not “after him”. -/
namespace Talmud.PresenceEverywhere
open Catalog

def paragraph8 : List String := ["ורבי", "אושעיא", "סבר", "שכינה", "בכל", "מקום", "דאמר", "רבי", "אושעיא", "מאי", "דכתיב", "(נחמיה", "ט,", "ו)", "אתה", "הוא", "ה'", "לבדך", "אתה", "עשית", "את", "השמים", "וגו'", "שלוחיך", "לא", "כשלוחי", "בשר", "ודם", "שלוחי", "בשר", "ודם", "ממקום", "שמשתלחים", "לשם", "מחזירים", "שליחותן", "אבל", "שלוחיך", "למקום", "שמשתלחין", "משם", "מחזירין", "שליחותן", "שנאמר", "(איוב", "לח,", "לה)", "התשלח", "ברקים", "וילכו", "ויאמרו", "לך", "הננו", "יבואו", "ויאמרו", "לא", "נאמר", "אלא", "וילכו", "ויאמרו", "מלמד", "שהשכינה", "בכל", "מקום"]
def paragraph9 : List String := ["ואף", "רבי", "ישמעאל", "סבר", "שכינה", "בכל", "מקום", "דתנא", "דבי", "רבי", "ישמעאל", "מנין", "ששכינה", "בכל", "מקום", "שנאמר", "(זכריה", "ב,", "ז)", "הנה", "המלאך", "הדובר", "בי", "יוצא", "ומלאך", "אחר", "יוצא", "לקראתו", "אחריו", "לא", "נאמר", "אלא", "לקראתו", "מלמד", "ששכינה", "בכל", "מקום"]

def words : List String := paragraph8 ++ paragraph9
abbrev returnsToSender (heavenlyMessenger : Bool) := !heavenlyMessenger
abbrev everywhere (wordIsTowardHim : Bool) := wordIsTowardHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 2 = ["רבי", "אושעיא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 65).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 5 = ["שלוחיך", "לא", "כשלוחי", "בשר", "ודם"]) ∧
    (returnsToSender h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 92).take 5 = ["אחריו", "לא", "נאמר", "אלא", "לקראתו"]) ∧
    (everywhere w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PresenceEverywhere
