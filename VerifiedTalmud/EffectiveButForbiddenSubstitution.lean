import VerifiedTalmud.Catalog
/-! 2a:1. Both groups share the prohibition. The first coordinate records permission and the second whether substitution takes effect. The legal effect coexists with prohibition. The number uses the Mishnah’s stated forty as the penalty label. -/
namespace Talmud.EffectiveButForbiddenSubstitution
open Catalog

def words : List String := ["מתני׳", "הכל", "ממירין", "אחד", "אנשים", "ואחד", "נשים", "לא", "שאדם", "רשאי", "להמיר", "אלא", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים"]

abbrev substitution (_woman performed : Bool) := (false, performed, if performed then 40 else 0)

theorem textualCase (w p : Bool) :
    ((words.drop 3).take 8 = ["אחד", "אנשים", "ואחד", "נשים", "לא", "שאדם", "רשאי", "להמיר"]) ∧
    ((substitution w p).1 = false ∧ substitution w p = substitution (!w) p) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (w : Bool) :
    ((words.drop 11).take 7 = ["אלא", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים"]) ∧
    (substitution w true = (false,true,40)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EffectiveButForbiddenSubstitution
