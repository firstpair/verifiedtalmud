import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11b:4. The paragraph cites only the opening of the Mishna’s clause. Its rule, supplied here from the Mishna, validates slaughter for the sake of a higher sanctity. The numbers rank the sanctities, and the offering is valid when the intended rank does not fall short of its own. On the same rule, slaughter for the sake of a lower sanctity is invalid: the shortfall is positive. -/
namespace Talmud.AzaryaBrotherRule
open Catalog

def words : List String := ["שמעון", "אחי", "עזריה", "אומר", "כו':"]

abbrev shortfall (intended actual : Nat) : Nat := actual - intended

def inPassage (p : Person) : Bool :=
  if p = «shimon-brother-of-azariah» then decide ((words.drop 0).take 3 = ["שמעון", "אחי", "עזריה"]) else
  false

theorem textualCase (intended actual : Nat) :
    (inPassage «shimon-brother-of-azariah» = true ∧
     (words.drop 0).take 4 = ["שמעון", "אחי", "עזריה", "אומר"]) ∧
    (actual < intended → shortfall intended actual = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (intended actual : Nat) :
    (inPassage «shimon-brother-of-azariah» = true ∧
     (words.drop 1).take 4 = ["אחי", "עזריה", "אומר", "כו':"]) ∧
    (intended < actual → 0 < shortfall intended actual) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.AzaryaBrotherRule
