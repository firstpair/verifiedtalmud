import VerifiedTalmud.Catalog
/-! 17b:3–4. A true flag marks the knife whose notch catches from both directions. A false flag marks the knife jagged on one side. The flag records whether the slaughterer also drew the knife back. Rav Huna son of Rav Neḥemya raises the contradiction to Rav Ashi. -/
namespace Talmud.KnifeNotchDirections
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "ג'", "מדות", "בסכין", "אוגרת", "לא", "ישחוט", "ואם", "שחט", "שחיטתו", "פסולה", "מסוכסכת", "לא", "ישחוט", "בה", "לכתחלה", "ואם", "שחט", "שחיטתו", "כשרה", "עולה", "ויורד", "בסכין", "שוחט", "בה", "לכתחלה"]
def paragraph4 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "נחמיה", "לרב", "אשי", "אמרת", "לן", "משמיה", "דרבא", "מסוכסכת", "פסולה", "והא", "(אמר", "רבא)", "מסוכסכת", "כשרה", "לא", "קשיא", "כאן", "שהוליך", "והביא", "כאן", "שהוליך", "ולא", "הביא"]

def words : List String := paragraph3 ++ paragraph4
abbrev validAfter (catches : Bool) := !catches
abbrev jaggedValid (drewBack : Bool) := !drewBack

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 34).take 1 = ["אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["אוגרת", "לא", "ישחוט", "ואם", "שחט", "שחיטתו", "פסולה"] ∧
     (words.drop 12).take 9 = ["מסוכסכת", "לא", "ישחוט", "בה", "לכתחלה", "ואם", "שחט", "שחיטתו", "כשרה"]) ∧
    (validAfter c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 7 = ["כאן", "שהוליך", "והביא", "כאן", "שהוליך", "ולא", "הביא"]) ∧
    (jaggedValid a ≠ jaggedValid b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KnifeNotchDirections
