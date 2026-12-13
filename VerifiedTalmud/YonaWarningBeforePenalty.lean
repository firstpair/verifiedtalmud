import VerifiedTalmud.Catalog
/-! 107a:1. Given the correspondence invoked by Rava in Rabbi Yona’s name, the source requirement, a mapping of penalties back to the source and a mapping of warnings forward suffice to transfer the condition. A valid implication from penalty to warning excludes a penalty where the warning is absent. It does not force a penalty from a warning. -/
namespace Talmud.YonaWarningBeforePenalty
open Catalog

def words : List String := ["רבא", "אמר", "כדרבי", "יונה", "דאמר", "רבי", "יונה", "אתיא", "שם", "שם", "מה", "להלן", "לא", "ענש", "אלא", "א\"כ", "הזהיר", "אף", "כאן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]

def hasPrerequisite (penalty warning : Prop) := penalty → warning

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 5).take 2 = ["רבי", "יונה"]) else
  false

theorem textualCase (p w q v : Prop) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 10).take 15 = ["מה", "להלן", "לא", "ענש", "אלא", "א\"כ", "הזהיר", "אף", "כאן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]) ∧
    (hasPrerequisite p w → (q → p) → (w → v) → hasPrerequisite q v) := by
  refine ⟨by decide, ?_⟩
  exact fun h back forward x => forward (h (back x))

theorem consequence (p w : Prop) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 17).take 8 = ["אף", "כאן", "לא", "ענש", "אלא", "אם", "כן", "הזהיר"]) ∧
    ((hasPrerequisite p w → ¬ w → ¬ p) ∧ hasPrerequisite False True) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h nw hp => nw (h hp),fun _ => True.intro⟩

end Talmud.YonaWarningBeforePenalty
