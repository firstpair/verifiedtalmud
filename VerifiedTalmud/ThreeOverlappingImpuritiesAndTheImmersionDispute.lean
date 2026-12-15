import VerifiedTalmud.Catalog
/-! 26a:7. Restrict the model to immersion for study and prayer. The other impurity can remain. Apply the closing dissent to all three cases in this mishna. -/
namespace Talmud.ThreeOverlappingImpuritiesAndTheImmersionDispute
open Catalog

def words : List String := ["מתני׳", "זב", "שראה", "קרי", "ונדה", "שפלטה", "שכבת", "זרע", "והמשמשת", "שראתה", "נדה", "צריכין", "טבילה", "ורבי", "יהודה", "פוטר:"]

abbrev dissenter := «rabbi-yehudah-b-ilai»
inductive Situation where | zav | discharge | subsequent deriving DecidableEq
abbrev casesListed := [Situation.zav,.discharge,.subsequent]
abbrev required (yehuda : Bool) (s : Situation) := s ∈ casesListed ∧ yehuda = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (s : Situation) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 12 = ["זב", "שראה", "קרי", "ונדה", "שפלטה", "שכבת", "זרע", "והמשמשת", "שראתה", "נדה", "צריכין", "טבילה"]) ∧
    (casesListed.Nodup ∧ required false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Situation) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["צריכין", "טבילה", "ורבי", "יהודה", "פוטר:"]) ∧
    (dissenter = «rabbi-yehudah-b-ilai» ∧ ¬ required true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeOverlappingImpuritiesAndTheImmersionDispute
