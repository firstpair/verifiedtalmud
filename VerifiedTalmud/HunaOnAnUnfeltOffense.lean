import VerifiedTalmud.Catalog
import VerifiedTalmud.TransgressionAndFamiliarity
/-! 20a:19. Rav Huna’s dictum and its correction coincide word for word with the earlier passage. The earlier argument distinguishes the appearance of permission from actual permission at every count. Applying the earlier threshold to this explanation of failing to notice an offense, the next occurrence changes the perceived status exactly after one earlier occurrence. -/
namespace Talmud.HunaOnAnUnfeltOffense
open Catalog

def words : List String := ["מאי", "שנא", "התם", "דאמר", "לא", "הרגיש", "ומאי", "שנא", "הכא", "דאמר", "לא", "באת", "לידו", "כדרב", "הונא", "דאמר", "רב", "הונא", "כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו", "הותרה", "לו", "סלקא", "דעתך", "אלא", "נעשית", "לו", "כהיתר"]

def here := words.drop 13
def earlier := TransgressionAndFamiliarity.words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 16).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 13 = ["כדרב", "הונא", "דאמר", "רב", "הונא", "כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו"] ∧
     (words.drop 30).take 4 = ["אלא", "נעשית", "לו", "כהיתר"]) ∧
    (here = earlier ∧ ((TransgressionAndFamiliarity.seemsAllowed n ∧ ¬ TransgressionAndFamiliarity.allowed n) ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(TransgressionAndFamiliarity.textualCase n).2⟩

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 2 = ["לא", "הרגיש"] ∧
     (words.drop 18).take 6 = ["כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה"] ∧
     (words.drop 30).take 4 = ["אלא", "נעשית", "לו", "כהיתר"]) ∧
    (here = earlier ∧ ((¬ TransgressionAndFamiliarity.seemsAllowed n ∧ TransgressionAndFamiliarity.seemsAllowed (n+1)) ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(TransgressionAndFamiliarity.consequence n).2⟩

end Talmud.HunaOnAnUnfeltOffense
