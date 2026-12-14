import VerifiedTalmud.Catalog
/-! 6b:2. Take three hundred crowned heads and three hundred sixty-five governors as stated. Apply one day’s loss to the stated number of governors. -/
namespace Talmud.RomeCrownsGovernors
open Catalog

def words : List String := ["ואמר", "רבי", "חמא", "בר", "חנינא", "תלת", "מאה", "קטירי", "תגא", "איכא", "בגרממיא", "של", "אדום", "ותלת", "מאה", "ושיתין", "וחמשה", "מרזבני", "איכא", "ברומי", "ובכל", "יומא", "נפקי", "הני", "לאפי", "הני", "ומקטיל", "חד", "מינייהו", "ומיטרדי", "לאוקמי", "מלכא"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 2).take 3 = ["חמא", "בר", "חנינא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 5).take 2 = ["תלת", "מאה"] ∧
     (words.drop 13).take 4 = ["ותלת", "מאה", "ושיתין", "וחמשה"]) ∧
    (a = 300 → b = 365 → b - a = 65 ∧ a + b = 665) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 26).take 3 = ["ומקטיל", "חד", "מינייהו"]) ∧
    (b = 365 → b - 1 = 364) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RomeCrownsGovernors
