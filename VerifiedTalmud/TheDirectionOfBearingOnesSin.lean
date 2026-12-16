import VerifiedTalmud.Catalog
/-! 93b:6. His view begins in the preceding paragraph. The two flags denote whether karet is the sanction in the respective passages. The analogy takes the Paschal passage as its source. As explained earlier for Rabbi Natan, the sanction for cursing is inferred from the Paschal text. Reversing the implication would leave the target undetermined when only the source is given. -/
namespace Talmud.TheDirectionOfBearingOnesSin
open Catalog

def words : List String := ["והאי", "חטאו", "ישא", "מאי", "עביד", "ליה", "כדאמרן"]

abbrev derive789 (paschal curse : Bool) := paschal = true → curse = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 0).take 6 = ["והאי", "חטאו", "ישא", "מאי", "עביד", "ליה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 6).take 1 = ["כדאמרן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 6 = ["והאי", "חטאו", "ישא", "מאי", "עביד", "ליה"]) ∧
    (derive789 true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 6).take 1 = ["כדאמרן"]) ∧
    (derive789 false true ∧ ¬ derive789 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDirectionOfBearingOnesSin
