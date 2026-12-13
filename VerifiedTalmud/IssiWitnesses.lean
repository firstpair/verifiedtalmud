import VerifiedTalmud.Catalog
/-! SOURCE Pesachim 113b:18 and Yoma 52b:6. Compare the six identifications before the question “what was his name?” separately from the two replies. MODELING Track the common catalog entry by the Yehuda alias. No identification of either father with another named sage. -/
namespace Talmud.IssiWitnesses
open Catalog

def paschal : List String := ["הוא", "יוסף", "איש", "הוצל", "הוא", "יוסף", "הבבלי", "הוא", "איסי", "בן", "גור", "אריה", "הוא", "איסי", "בן", "יהודה", "הוא", "איסי", "בן", "גמליאל", "הוא", "איסי", "בן", "מהללאל", "ומה", "שמו", "איסי", "בן", "עקביה", "שמו"]
def atonement : List String := ["הוא", "יוסף", "איש", "הוצל", "הוא", "יוסף", "הבבלי", "הוא", "איסי", "בן", "יהודה", "הוא", "איסי", "בן", "גור", "אריה", "הוא", "איסי", "בן", "גמליאל", "הוא", "איסי", "בן", "מהללאל", "ומה", "שמו", "איסי", "בן", "עקיבא", "שמו"]

def pAliases := [paschal.take 4, (paschal.drop 4).take 3, (paschal.drop 7).take 5,
  (paschal.drop 12).take 4, (paschal.drop 16).take 4, (paschal.drop 20).take 4]
def yAliases := [atonement.take 4, (atonement.drop 4).take 3, (atonement.drop 7).take 4,
  (atonement.drop 11).take 5, (atonement.drop 16).take 4, (atonement.drop 20).take 4]
def identifies (p : Person) (xs : List (List String)) :=
  p = «issi-b-yehudah» ∧ ["הוא","איסי","בן","יהודה"] ∈ xs
theorem partition : pAliases.flatten = paschal.take 24 ∧ yAliases.flatten = atonement.take 24 ∧
    pAliases.Nodup ∧ yAliases.Nodup := by decide
theorem transposed : pAliases.Perm yAliases ∧ pAliases ≠ yAliases := by
  constructor
  · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
  · decide
theorem invariant (p : Person) : identifies p pAliases ↔ identifies p yAliases :=
  and_congr_right fun _ => transposed.1.mem_iff
theorem positions : identifies «issi-b-yehudah» pAliases ∧ identifies «issi-b-yehudah» yAliases ∧
    pAliases[3]? = yAliases[2]? ∧ pAliases[3]? ≠ yAliases[3]? := by
  unfold identifies
  decide
theorem finalAnswers :
    (paschal.drop 24).take 4 = (atonement.drop 24).take 4 ∧
    paschal[28]? = some "עקביה" ∧ atonement[28]? = some "עקיבא" ∧
    paschal.drop 29 = atonement.drop 29 := by decide
theorem mismatch (name : String) :
    ¬ (paschal[28]? = some name ∧ atonement[28]? = some name) := by
  rw [finalAnswers.2.1, finalAnswers.2.2.1]
  rintro ⟨h,k⟩
  exact (by decide : some "עקביה" ≠ some "עקיבא") (h.trans k.symm)

end Talmud.IssiWitnesses
