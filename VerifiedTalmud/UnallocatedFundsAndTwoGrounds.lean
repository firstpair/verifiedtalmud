import VerifiedTalmud.Catalog
/-! 25a:1. The last coordinate records disposition as a gift offering. Yoḥanan invokes the received rule for a nazirite’s unallocated funds. The ground changes to the verse about surplus while the proposed destination of these funds agrees. -/
namespace Talmud.UnallocatedFundsAndTwoGrounds
open Catalog

def words : List String := ["והלא", "דמי", "חטאת", "מעורבין", "בהן", "א\"ר", "יוחנן", "הלכה", "היא", "בנזיר", "ר\"ל", "אמר", "(ויקרא", "כב,", "יח)", "לכל", "נדריהם", "ולכל", "נדבותם", "התורה", "אמרה", "מותר", "נדר", "יהא", "לנדבה"]

inductive Ground where | tradition | surplus deriving DecidableEq
abbrev report (yochanan : Bool) := if yochanan then («rabbi-yochanan-b-napacha»,Ground.tradition,true) else («rabbi-shimon-b-lakish»,Ground.surplus,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["והלא", "דמי", "חטאת", "מעורבין", "בהן"] ∧
     (words.drop 7).take 3 = ["הלכה", "היא", "בנזיר"]) ∧
    (report true = («rabbi-yochanan-b-napacha»,.tradition,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["מותר", "נדר", "יהא", "לנדבה"]) ∧
    ((report false).2.1 = .surplus ∧ (report false).2.1 ≠ (report true).2.1 ∧ (report false).2.2 = (report true).2.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnallocatedFundsAndTwoGrounds
