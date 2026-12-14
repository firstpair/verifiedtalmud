import VerifiedTalmud.Catalog
/-! 12b:1. The flags mark produce of the same year and of the same crop. Teruma and tithes are not taken from new for old or old for new. The flags mark the third and sixth years of the cycle. In those years the second tithe is replaced by the poor man’s tithe. -/
namespace Talmud.NoTithingAcrossTheYear
open Catalog

def words : List String := ["משתבא", "השמש", "אין", "תורמין", "ומעשרין", "מזה", "על", "זה", "לפי", "שאין", "תורמין", "ומעשרין", "לא", "מן", "החדש", "על", "הישן", "ולא", "מן", "הישן", "על", "החדש", "אם", "היתה", "שניה", "נכנסת", "לשלישית", "שניה", "מעשר", "ראשון", "ומעשר", "שני", "שלישית", "מעשר", "ראשון", "ומעשר", "עני"]

abbrev mayTitheTogether (sameYear sameCrop : Bool) := sameYear && sameCrop
abbrev poorTithe (thirdYear sixthYear : Bool) := thirdYear || sixthYear

theorem textualCase (c : Bool) :
    ((words.drop 8).take 9 = ["לפי", "שאין", "תורמין", "ומעשרין", "לא", "מן", "החדש", "על", "הישן"]) ∧
    (mayTitheTogether true true = true ∧ mayTitheTogether false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 32).take 5 = ["שלישית", "מעשר", "ראשון", "ומעשר", "עני"]) ∧
    (poorTithe true s = true ∧ poorTithe false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoTithingAcrossTheYear
