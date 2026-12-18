import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:9. The Hebrew reads Rabbi Elazar and the aligned English reads Rabbi Eliezer. Use a passage-specific entry and compare the two clauses of the exposition. Track necessary preparations in this reading without inferring the final practical rule. -/
namespace Talmud.BakingAndCookingInTheVerse
open Catalog

def words : List String := ["ותנא", "מייתי", "לה", "מהכא", "(שמות", "טז,", "כג)", "את", "אשר", "תאפו", "אפו", "ואת", "אשר", "תבשלו", "בשלו", "מכאן", "אמר", "רבי", "אלעזר", "אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל", "מכאן", "סמכו", "חכמים", "לערובי", "תבשילין", "מן", "התורה"]

abbrev basis (baking baked cooked : Bool) := if baking then baked else cooked

def inPassage (p : Person) : Bool :=
  if p = «elazar-eruv-beitzah-15b» then decide ((words.drop 17).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «elazar-eruv-beitzah-15b» = true ∧
     (words.drop 7).take 8 = ["את", "אשר", "תאפו", "אפו", "ואת", "אשר", "תבשלו", "בשלו"] ∧
     (words.drop 19).take 10 = ["אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל"]) ∧
    (basis true b c ≠ basis false b c ↔ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (b c : Bool) :
    ((words.drop 19).take 10 = ["אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל"] ∧
     (words.drop 29).take 7 = ["מכאן", "סמכו", "חכמים", "לערובי", "תבשילין", "מן", "התורה"]) ∧
    ((basis true b c && basis false b c) = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.BakingAndCookingInTheVerse
