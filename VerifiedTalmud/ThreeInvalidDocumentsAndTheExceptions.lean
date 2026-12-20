import VerifiedTalmud.Catalog
/-! 86a:7–9, 86a:10, 86a:13, 86a:14, 86a:17–18. Assume a common answer on leaving. Permission to marry initially in the cited case still puts it outside this comparison of three documents. On Rabbi Meir’s premise the consequence for the child suffices by itself. Leave the document category open in testing that reason. The three are drawn from ordinary documents. The folded form remains outside the discussion under either decision about leaving. The suggested distinction works only if the three do not require leaving. The further reply uses Rabbi Meir’s view on lineage when that distinction fails. Represent the earlier objections by one class and the missing declaration for a document from abroad by another. Each exclusion is indispensable when the other class is absent. -/
namespace Talmud.ThreeInvalidDocumentsAndTheExceptions
open Catalog

def paragraph7 : List String := ["גמ׳", "ותו", "ליכא", "והא", "איכא", "גט", "ישן", "התם", "לא", "תצא", "הכא", "תצא"]
def paragraph8 : List String := ["הניחא", "למ\"ד", "הכא", "תצא", "אלא", "למ\"ד", "הכא", "לא", "תצא", "מאי", "איכא", "למימר"]
def paragraph9 : List String := ["התם", "תינשא", "לכתחלה", "הכא", "דיעבד"]
def paragraph10 : List String := ["והא", "איכא", "גט", "קרח", "התם", "הוולד", "ממזר", "הכא", "הולד", "כשר"]
def paragraph13 : List String := ["הניחא", "למ\"ד", "הכא", "לא", "תצא", "אלא", "למ\"ד", "הכא", "תצא", "מאי", "איכא", "למימר", "במקושר", "לא", "קא", "מיירי"]
def paragraph14 : List String := ["והא", "איכא", "שלום", "מלכות", "התם", "תצא", "הכא", "לא", "תצא"]
def paragraph17 : List String := ["מנינא", "דרישא", "למעוטי", "מאי", "ומנינא", "דסיפא", "למעוטי", "מאי"]
def paragraph18 : List String := ["מנינא", "דרישא", "למעוטי", "הני", "דאמרן"]
def context86ap4 : List String := ["מתני׳", "שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הוולד", "כשר"]
def context86ap11 : List String := ["הניחא", "לרבי", "מאיר", "(דאמר", "כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין", "הולד", "ממזר)", "אלא", "לרבנן", "מאי", "איכא", "למימר"]
def context86ap12 : List String := ["התם", "תצא", "הכא", "לא", "תצא"]
def context86ap16 : List String := ["הניחא", "לר'", "מאיר", "אלא", "לרבנן", "מאי", "איכא", "למימר)", "מוקים", "לה", "כדרבי", "מאיר", "והתם", "הולד", "ממזר", "הכא", "הולד", "כשר"]
def context86ap19 : List String := ["מנינא", "דסיפא", "למעוטי", "הא", "דתניא", "המביא", "גט", "ממדינת", "הים", "נתנו", "לה", "ולא", "אמר", "(לה)", "בפני", "נכתב", "ובפני", "נחתם", "יוציא", "והולד", "ממזר", "דברי", "רבי", "מאיר"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18

def listed (allowedFirst _mustLeave childExcluded folded : Bool) :=
  !allowedFirst && !childExcluded && !folded
def sameDecision (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context86ap11.drop 1).take 2 = ["לרבי", "מאיר"]) else
  false

theorem oldBill (l : Bool) :
    ((context86ap4.drop 1).take 7 = ["שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הוולד", "כשר"] ∧
     (words.drop 3).take 4 = ["והא", "איכא", "גט", "ישן"] ∧
     (words.drop 18).take 3 = ["הכא", "לא", "תצא"] ∧
     (words.drop 24).take 5 = ["התם", "תינשא", "לכתחלה", "הכא", "דיעבד"]) ∧
    (listed true l false false = false ∧ listed false l false false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem lineage (l f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 10 = ["והא", "איכא", "גט", "קרח", "התם", "הוולד", "ממזר", "הכא", "הולד", "כשר"]) ∧
    (listed false l true f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem excludedForm (l : Bool) :
    ((context86ap12.drop 0).take 5 = ["התם", "תצא", "הכא", "לא", "תצא"] ∧
     (words.drop 46).take 9 = ["הכא", "תצא", "מאי", "איכא", "למימר", "במקושר", "לא", "קא", "מיירי"]) ∧
    (listed false l false true ≠ listed false l false false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem royalDating (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context86ap16.drop 8).take 4 = ["מוקים", "לה", "כדרבי", "מאיר"] ∧
     (words.drop 55).take 9 = ["והא", "איכא", "שלום", "מלכות", "התם", "תצא", "הכא", "לא", "תצא"]) ∧
    (sameDecision true l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem counts (a b : Bool) :
    ((context86ap4.drop 1).take 7 = ["שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הוולד", "כשר"] ∧
     (context86ap19.drop 0).take 9 = ["מנינא", "דסיפא", "למעוטי", "הא", "דתניא", "המביא", "גט", "ממדינת", "הים"] ∧
     (words.drop 64).take 8 = ["מנינא", "דרישא", "למעוטי", "מאי", "ומנינא", "דסיפא", "למעוטי", "מאי"] ∧
     (words.drop 72).take 5 = ["מנינא", "דרישא", "למעוטי", "הני", "דאמרן"]) ∧
    ((!(a || b) ≠ !a ↔ a = false ∧ b = true) ∧ (!(a || b) ≠ !b ↔ b = false ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeInvalidDocumentsAndTheExceptions
