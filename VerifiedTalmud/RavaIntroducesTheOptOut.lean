import VerifiedTalmud.Catalog
/-! 77a:19. The attribution ends with the introduction of a hypothetical speaker. The substance of the declaration comes on the next folio. Use the continuation at Gittin 77b, paragraph 1, as an explicit modeling assumption. Test a declaration declining a rabbinic provision made for the declarant’s benefit. The quoted introductory words alone do not establish the rule. -/
namespace Talmud.RavaIntroducesTheOptOut
open Catalog

def words : List String := ["וכדרבא", "דאמר", "רבא", "האומר"]

abbrev speech1241 := words.drop 3
abbrev decline1241 (forOwnBenefit declines : Bool) := forOwnBenefit && declines

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["וכדרבא", "דאמר", "רבא", "האומר"]) ∧
    (words.length = 4 ∧ speech1241 = ["האומר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (own : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 3 = ["דאמר", "רבא", "האומר"]) ∧
    (decline1241 own true ≠ decline1241 own false ↔ own = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

end Talmud.RavaIntroducesTheOptOut
