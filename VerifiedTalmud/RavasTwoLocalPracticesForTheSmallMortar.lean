import VerifiedTalmud.Catalog
/-! 14b:1. Follow the aligned interpretation of us as Babylonia and them as Eretz Yisrael in Rava’s answer. Hold the activity fixed. Opposite outcomes occur exactly across the two local contexts. -/
namespace Talmud.RavasTwoLocalPracticesForTheSmallMortar
open Catalog

def words : List String := ["רבא", "אמר", "לא", "קשיא", "הא", "לן", "והא", "להו"]

abbrev teacher := «rava»
inductive Locale where | babylonia | landOfIsrael deriving DecidableEq
abbrev permitsSmall (l : Locale) := l == .babylonia

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Locale) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["רבא", "אמר", "לא", "קשיא", "הא", "לן", "והא", "להו"]) ∧
    (teacher = «rava» ∧ (permitsSmall l = true ↔ l = .babylonia)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Locale) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["הא", "לן", "והא", "להו"]) ∧
    (permitsSmall a ≠ permitsSmall b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavasTwoLocalPracticesForTheSmallMortar
