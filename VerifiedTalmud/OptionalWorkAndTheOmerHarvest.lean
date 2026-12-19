import VerifiedTalmud.Catalog
/-! 9a:4. Rabbi Yishmael compares harvesting to ordinary discretionary plowing. In the three instances the analogy tests discretionary character, independently of whether the act is a harvest. The harvest of the omer is obligatory, so this particular restriction on ordinary work does not reach it. -/
namespace Talmud.OptionalWorkAndTheOmerHarvest
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר", "מה", "חריש", "רשות", "אף", "קציר", "רשות", "יצא", "קציר", "העומר", "שהוא", "מצוה"]

inductive Work where
  | plow | harvest | omer
  deriving DecidableEq
def optionalWork (w : Work) := w != .omer
def covered (w : Work) := optionalWork w == optionalWork .plow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (w : Work) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["מה", "חריש", "רשות", "אף", "קציר", "רשות"]) ∧
    (covered w = true ↔ optionalWork w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 5 = ["יצא", "קציר", "העומר", "שהוא", "מצוה"]) ∧
    (covered .harvest = true ∧ covered .omer = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OptionalWorkAndTheOmerHarvest
