import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:8. The flag marks that the earlier derivation was rejected (“rather”); Rava of Barnish then gives his own. “Rather” introduces it only after the rejection. -/
namespace Talmud.RavaOfBarnishDerives
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "מברניש"]

abbrev givesDerivation (firstRejected : Bool) (p : Person) : Bool := firstRejected && decide (p = «rava-of-barnish»)

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "מברניש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     (words.drop 0).take 4 = ["אלא", "אמר", "רבא", "מברניש"]) ∧
    (givesDerivation r «rava-of-barnish» = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava-of-barnish» = true ∧
     (words.drop 0).take 2 = ["אלא", "אמר"]) ∧
    (givesDerivation false «rava-of-barnish» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOfBarnishDerives
