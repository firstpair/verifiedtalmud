import VerifiedTalmud.Catalog
/-! 4a:2. Use Rabbi Yishmael’s Shabbat interpretation with optional plowing as the exemplar. The omer harvest alone is treated as commanded among the three examples. -/
namespace Talmud.TheOmerAndOptionalReaping
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר", "מה", "חריש", "רשות", "אף", "קציר", "רשות", "יצא", "קציר", "העומר", "שהיא", "מצוה"]

inductive Work where | plow | ordinaryHarvest | omer deriving DecidableEq
abbrev optionalWork (w : Work) := w ≠ .omer
abbrev covered (w : Work) := w = .plow ∨ (w ≠ .plow ∧ optionalWork w)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["מה", "חריש", "רשות", "אף", "קציר", "רשות"]) ∧
    (covered .plow ∧ covered .ordinaryHarvest) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Work) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 5 = ["יצא", "קציר", "העומר", "שהיא", "מצוה"]) ∧
    (¬ covered w ↔ w = .omer) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheOmerAndOptionalReaping
