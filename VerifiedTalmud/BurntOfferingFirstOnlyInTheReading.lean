import VerifiedTalmud.Catalog
/-! 90a:17–18. The first flag says it is the offerings of a woman after childbirth, the second that we ask about the order of the verse rather than of the sacrifice. Everywhere else the sin offering precedes. The baraita’s tanna, written ר"א, is left unnamed. Rava: the verse placed the burnt offering first only in the reading; in the sacrifice the sin offering still comes first. -/
namespace Talmud.BurntOfferingFirstOnlyInTheReading
open Catalog

def paragraph17 : List String := ["כל", "מקום", "שבא", "על", "חטא", "חטאת", "קודמת", "וכאן", "עולה", "קודמת", "וכל", "מקום", "ששנים", "באים", "תחת", "חטאת", "חטאת", "קודמת", "וכאן", "עולה", "קודמת"]
def paragraph18 : List String := ["אמר", "רבא", "למקראה", "הקדימה", "הכתוב:"]

def words : List String := paragraph17 ++ paragraph18
abbrev precedes (birthCase inText : Bool) : String := if birthCase && inText then "burnt" else "sin"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 3 = ["אמר", "רבא", "למקראה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["כל", "מקום", "שבא", "על", "חטא", "חטאת", "קודמת", "וכאן", "עולה", "קודמת"]) ∧
    (precedes false t = "sin") := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 2 = ["למקראה", "הקדימה"]) ∧
    (precedes true false = "sin" ∧ precedes true true = "burnt") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurntOfferingFirstOnlyInTheReading
