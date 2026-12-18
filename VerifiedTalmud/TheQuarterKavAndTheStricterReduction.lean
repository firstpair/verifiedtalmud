import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94a:10–13. Ravin bar Rav Naḥman is named in the mnemonic. The objection itself is anonymous. Measure a quarter-kav and the admixture in common units per se’a. The reply distinguishes excess from the stricter planting rule at equality. At the threshold itself, if a quarter contains at least two units then removing one suffices and leaves some foreign seed. This tests the stated stringency alone. -/
namespace Talmud.TheQuarterKavAndTheStricterReduction
open Catalog

def paragraph10 : List String := ["(סימן", "כל", "תרי", "שטרי", "דראבין", "בר", "רב", "נחמן", "אונאה", "וקבלנותא)"]
def paragraph11 : List String := ["מיתיבי", "כל", "סאה", "שיש", "בה", "רובע", "ממין", "אחר", "ימעט", "סברוה", "דרובע", "דכלאים", "כיותר", "מרובע", "דהכא", "וקא", "תני", "ימעט"]
def paragraph12 : List String := ["לא", "רובע", "דכלאים", "כי", "רובע", "דהכא", "דמי"]
def paragraph13 : List String := ["אי", "הכי", "אמאי", "ימעט", "משום", "חומרא", "דכלאים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev sale1438 (quarter foreignUnits : Nat) := quarter < foreignUnits
abbrev planting1438 (quarter foreignUnits : Nat) := quarter ≤ foreignUnits

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-nahman» then decide ((words.drop 4).take 4 = ["דראבין", "בר", "רב", "נחמן"]) else
  false

theorem textualCase (q x : Nat) :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 4).take 4 = ["דראבין", "בר", "רב", "נחמן"] ∧
     (words.drop 11).take 8 = ["כל", "סאה", "שיש", "בה", "רובע", "ממין", "אחר", "ימעט"] ∧
     (words.drop 28).take 7 = ["לא", "רובע", "דכלאים", "כי", "רובע", "דהכא", "דמי"]) ∧
    ((planting1438 q x ∧ ¬ sale1438 q x) ↔ x = q) := by
  refine ⟨by decide, ?_⟩
  unfold planting1438 sale1438
  omega

theorem consequence (q : Nat) :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 35).take 7 = ["אי", "הכי", "אמאי", "ימעט", "משום", "חומרא", "דכלאים"]) ∧
    (2 ≤ q → 0 < q-1 ∧ ¬planting1438 q (q-1)) := by
  refine ⟨by decide, ?_⟩
  unfold planting1438
  omega

end Talmud.TheQuarterKavAndTheStricterReduction
