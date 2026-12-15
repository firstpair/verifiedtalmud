import VerifiedTalmud.Catalog
/-! 6b:1. From the first Pesaḥ (14 Nisan, a thirty-day month) to the second (14 Iyar) is thirty days, the span for studying a festival’s laws; the numbers are the month length and the two dates. There were men impure through a corpse at the first Pesaḥ; flags: impure men were present, it was the first Pesaḥ. -/
namespace Talmud.MosesAtTheFirstPesachWarnsOfTheSecond
open Catalog

def words : List String := ["שהרי", "משה", "עומד", "בפסח", "ראשון", "ומזהיר", "על", "הפסח", "שני", "שנאמר", "(במדבר", "ט,", "ב)", "ויעשו", "בני", "ישראל", "את", "הפסח", "במועדו", "וכתיב", "(במדבר", "ט,", "ו)", "ויהי", "אנשים", "אשר", "היו", "טמאים", "לנפש", "אדם"]

abbrev daysUntil (monthLen fromDay toDay : Nat) : Nat := monthLen - fromDay + toDay
abbrev warnsSecond (impurePresent atFirst : Bool) : Bool := impurePresent && atFirst

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 1).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 9 = ["שהרי", "משה", "עומד", "בפסח", "ראשון", "ומזהיר", "על", "הפסח", "שני"]) ∧
    (daysUntil 30 14 14 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 23).take 7 = ["ויהי", "אנשים", "אשר", "היו", "טמאים", "לנפש", "אדם"]) ∧
    (warnsSecond true true = true ∧ warnsSecond false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAtTheFirstPesachWarnsOfTheSecond
