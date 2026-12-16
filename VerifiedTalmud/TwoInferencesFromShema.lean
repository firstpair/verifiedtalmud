import VerifiedTalmud.Catalog
/-! 15a:10. Rabbi Yosei derives both rules. In a language understood by the reader the audibility test still matters. The language can be any that the reader understands. Only these two conditions are modeled. -/
namespace Talmud.TwoInferencesFromShema
open Catalog

def words : List String := ["ור'", "יוסי", "תרתי", "שמע", "מינה."]

abbrev passes544 (understands audible : Bool) := understands && audible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ור'", "יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ור'", "יוסי", "תרתי", "שמע", "מינה."]) ∧
    (passes544 true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ור'", "יוסי", "תרתי", "שמע", "מינה."]) ∧
    (passes544 u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoInferencesFromShema
