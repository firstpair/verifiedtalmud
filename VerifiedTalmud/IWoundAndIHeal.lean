import VerifiedTalmud.Catalog
/-! 68a:18–19. The first flag says wounding and healing are in one person, the second that death and life are read by analogy to them. Rava reads: what I kill, I revive, as what I wound I heal. Just as wounding and healing are in one person, so death and life are in one person; without the analogy, or without one recipient of wound and healing, the inference fails. -/
namespace Talmud.IWoundAndIHeal
open Catalog

def paragraph18 : List String := ["רבא", "רמי", "כתיב", "(דברים", "לב,", "לט)", "אני", "אמית", "ואחיה", "וכתיב", "מחצתי", "ואני", "ארפא", "השתא", "אחויי", "מחיי", "מרפא", "לא", "כל", "שכן", "אלא", "אמר", "הקב\"ה", "מה", "שאני", "ממית", "אני", "מחיה", "כמו", "שמחצתי", "ואני", "ארפא"]
def paragraph19 : List String := ["ת\"ר", "אני", "אמית", "ואחיה", "יכול", "מיתה", "באחד", "וחיים", "באחד", "כדרך", "שהעולם", "נוהג", "ת\"ל", "מחצתי", "ואני", "ארפא", "מה", "מכה", "ורפואה", "באחד", "אף", "מיתה", "וחיים", "באחד", "מכאן", "תשובה", "לאומרים", "אין", "תחיית", "המתים", "מן", "התורה", "דבר", "אחר", "בתחלה", "מה", "שאני", "ממית", "אני", "מחיה", "והדר", "מה", "שמחצתי", "ואני", "ארפא:"]

def words : List String := paragraph18 ++ paragraph19
abbrev sameOneRevived (woundHealSame analogy : Bool) : Bool := woundHealSame && analogy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "רמי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["מה", "שאני", "ממית", "אני", "מחיה"]) ∧
    (sameOneRevived true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 48).take 8 = ["מה", "מכה", "ורפואה", "באחד", "אף", "מיתה", "וחיים", "באחד"]) ∧
    (sameOneRevived true false = false ∧ sameOneRevived false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.IWoundAndIHeal
