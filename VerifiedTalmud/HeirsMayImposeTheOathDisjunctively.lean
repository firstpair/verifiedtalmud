import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48a:14–15. The first flag marks the husband’s waiver; the second marks that his heirs demand the oath, which they may. The first flag marks a widow, the second that she herself swears. The widow swears herself; for a divorcee who died, her heirs swear. Rav Shemaya, written רב שמעי׳, is the catalog’s rav-shemaya. -/
namespace Talmud.HeirsMayImposeTheOathDisjunctively
open Catalog

def paragraph14 : List String := ["ת\"ש", "אבל", "יורשיו", "משביעין", "אותה", "ואת", "יורשיה", "ואת", "הבאין", "ברשותה"]
def paragraph15 : List String := ["אמר", "רב", "שמעי'", "לצדדין", "קתני", "אותה", "באלמנה", "ויורשיה", "בגרושה"]

def words : List String := paragraph14 ++ paragraph15
abbrev oathImposed (stipulatedNoOath byHisHeirs : Bool) := !stipulatedNoOath || byHisHeirs
abbrev swornBy (widow herself : Bool) := if widow then herself else !herself

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 10).take 4 = ["אמר", "רב", "שמעי'", "לצדדין"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 1).take 6 = ["אבל", "יורשיו", "משביעין", "אותה", "ואת", "יורשיה"]) ∧
    (oathImposed true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 13).take 6 = ["לצדדין", "קתני", "אותה", "באלמנה", "ויורשיה", "בגרושה"]) ∧
    (swornBy true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeirsMayImposeTheOathDisjunctively
