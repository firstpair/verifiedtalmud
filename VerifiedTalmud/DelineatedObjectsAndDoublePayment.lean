import VerifiedTalmud.Catalog
/-! 64b:6–7. First flag: the item was stolen; second: it is clearly delineated. It would include only delineated objects, which is why the method is rejected. Flags: amplification, restriction, amplification. Read as the school of Rabbi Yishmael taught (taken as rabbi-yishmael-b-elisha), the verse amplifies, restricts and amplifies. -/
namespace Talmud.DelineatedObjectsAndDoublePayment
open Catalog

def paragraph6 : List String := ["ותו", "שדי", "חמור", "בין", "המצא", "לתמצא", "לאתויי", "מאי", "אי", "לאתויי", "דבר", "שאין", "בעלי", "חיים", "משור", "נפקא", "אלא", "לאתויי", "דבר", "מסויים"]
def paragraph7 : List String := ["א\"ה", "שה", "למה", "לי", "אלא", "ריבה", "ומיעט", "וריבה", "הוא", "כדתנא", "דבי", "רבי", "ישמעאל"]

def words : List String := paragraph6 ++ paragraph7
abbrev doublePay (stolen delineated : Bool) : Bool := stolen && delineated
abbrev includesAll (ampFirst restrictMid ampLast : Bool) : Bool := ampFirst && restrictMid && ampLast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 31).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 4 = ["אלא", "לאתויי", "דבר", "מסויים"]) ∧
    (doublePay true true = true ∧ doublePay true false = false ∧ doublePay false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 5 = ["אלא", "ריבה", "ומיעט", "וריבה", "הוא"]) ∧
    (includesAll true true true = true ∧ includesAll a r false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.DelineatedObjectsAndDoublePayment
