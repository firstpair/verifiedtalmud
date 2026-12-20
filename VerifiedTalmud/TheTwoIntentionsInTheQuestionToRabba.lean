import VerifiedTalmud.Catalog
/-! 3a:16. Rabba’s reason prompts a search for both writing and signing for her sake. Under the first descriptions the two one-sided requirements cannot each give that conjunction on all inputs. They separate precisely on mixed cases. The next line first tests Rabbi Meir’s signing rule. Compare the later solution for the other view. Valid writing may suffice without signatures while improper signatures, when present, still matter. -/
namespace Talmud.TheTwoIntentionsInTheQuestionToRabba
open Catalog

def words : List String := ["ולרבה", "דאמר", "לפי", "שאין", "בקיאין", "לשמה", "מאן", "האי", "תנא", "דבעי", "כתיבה", "לשמה", "ובעי"]
def context3bp1 : List String := ["חתימה", "לשמה", "אי", "רבי", "מאיר", "חתימה", "בעי", "כתיבה", "לא", "בעי", "דתנן", "אין", "כותבין", "במחובר", "לקרקע", "כתבו", "על", "המחובר", "לקרקע", "תלשו", "חתמו", "ונתנו", "לה", "כשר"]
def context3bp2 : List String := ["אי", "רבי", "אלעזר", "כתיבה", "בעי", "חתימה", "לא", "בעי", "וכי", "תימא", "לעולם", "רבי", "אלעזר", "היא", "וכי", "לא", "בעי", "רבי", "אלעזר", "חתימה", "לשמה", "מדאורייתא", "מדרבנן", "בעי", "והא", "שלשה", "גיטין", "פסולין", "דרבנן", "ולא", "בעי", "רבי", "אלעזר", "חתימה", "לשמה"]
def context4ap2 : List String := ["אלא", "לעולם", "רבי", "אלעזר", "היא", "וכי", "לא", "בעי", "רבי", "אלעזר", "חתימה", "היכא", "דליכא", "עדים", "כלל", "היכא", "דאיכא", "עדים", "בעי", "דאמר", "רבי", "אבא", "מודה", "רבי", "אלעזר", "במזוייף", "מתוכו", "שהוא", "פסול"]


def both (writing signing : Bool) := writing && signing
def validIfSigned (writing hasSignatures proper : Bool) :=
  writing && (!hasSignatures || proper)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["ולרבה", "דאמר"]) else
  if p = «rabbi-meir» then decide ((context3bp1.drop 2).take 3 = ["אי", "רבי", "מאיר"]) else
  false

theorem target (w s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context3bp1.drop 0).take 2 = ["חתימה", "לשמה"] ∧
     (context3bp2.drop 0).take 8 = ["אי", "רבי", "אלעזר", "כתיבה", "בעי", "חתימה", "לא", "בעי"] ∧
     (words.drop 2).take 11 = ["לפי", "שאין", "בקיאין", "לשמה", "מאן", "האי", "תנא", "דבעי", "כתיבה", "לשמה", "ובעי"]) ∧
    ((both w s ≠ w ∨ both w s ≠ s) ↔ w ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem conditional (w s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context3bp2.drop 0).take 8 = ["אי", "רבי", "אלעזר", "כתיבה", "בעי", "חתימה", "לא", "בעי"] ∧
     (context4ap2.drop 15).take 4 = ["היכא", "דאיכא", "עדים", "בעי"] ∧
     (words.drop 6).take 7 = ["מאן", "האי", "תנא", "דבעי", "כתיבה", "לשמה", "ובעי"]) ∧
    (validIfSigned w true s = both w s ∧ validIfSigned w false s = w ∧ (validIfSigned w false s ≠ validIfSigned w true s ↔ w = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheTwoIntentionsInTheQuestionToRabba
