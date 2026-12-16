import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139b:19. The passage begins by repeating the mishna’s permission. The first field records the source of the ruling. Yaakov Korha introduces the reason. Its content about color continues on 140a. The two roles are distinct. -/
namespace Talmud.KorhaAndTheMustardStrainer
open Catalog

def words : List String := ["ונותנין", "ביצה", "במסננת:", "תני", "יעקב", "קרחה"]

abbrev account477 (explanation : Bool) := if explanation then "Yaakov Korha" else "mishna"
abbrev attributed477 := (account477 false,account477 true)

def inPassage (p : Person) : Bool :=
  if p = «yaakov-korha» then decide ((words.drop 4).take 2 = ["יעקב", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «yaakov-korha» = true ∧
     (words.drop 0).take 3 = ["ונותנין", "ביצה", "במסננת:"]) ∧
    (attributed477.1 = "mishna") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yaakov-korha» = true ∧
     (words.drop 3).take 3 = ["תני", "יעקב", "קרחה"]) ∧
    (attributed477.2 = "Yaakov Korha" ∧ attributed477.1 ≠ attributed477.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KorhaAndTheMustardStrainer
