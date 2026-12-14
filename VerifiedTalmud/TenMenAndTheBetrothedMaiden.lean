import VerifiedTalmud.Catalog
/-! 66b:13. Code 1 is stoning, 2 strangulation. On the first view all are stoned. Only the first is stoned and all the rest strangled. ר׳ here is Rabbi Yehuda HaNasi, as the English has it. -/
namespace Talmud.TenMenAndTheBetrothedMaiden
open Catalog

def words : List String := ["כדתניא", "באו", "עליה", "עשרה", "בני", "אדם", "ועדיין", "היא", "בתולה", "כולם", "בסקילה", "ר'", "אומר", "הראשון", "בסקילה", "וכולן", "בחנק"]

abbrev rabbisPenalty (stillVirgin : Bool) : Nat := if stillVirgin then 1 else 2
abbrev rabbiPenalty (first : Bool) : Nat := if first then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 3 = ["ר'", "אומר", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 10 = ["באו", "עליה", "עשרה", "בני", "אדם", "ועדיין", "היא", "בתולה", "כולם", "בסקילה"]) ∧
    (rabbisPenalty true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 4 = ["הראשון", "בסקילה", "וכולן", "בחנק"]) ∧
    (rabbiPenalty false = 2 ∧ rabbiPenalty true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenMenAndTheBetrothedMaiden
