import VerifiedTalmud.Catalog
/-! 95b:12–13. Extract the paired status formulas under Rav Huna’s interpretation, which is questioned on the next page. -/
namespace Talmud.YevamaAnalogy
open Catalog

def words : List String := ["דרב", "אמר", "הרי", "היא", "כאשת", "איש", "ואסורה", "ליבם", "ושמואל", "אמר", "אינה", "כאשת", "איש", "ושריא", "ליה"]

def phrase (s : List String) (p : Person) :=
  if p = «rav» then (s.drop 2).take 4 else if p = «shmuel-(amora)» then (s.drop 10).take 3 else []
def married (s : List String) (p : Person) := phrase s p = ["הרי","היא","כאשת","איש"]
theorem formulas : married words «rav» ∧ phrase words «shmuel-(amora)» = ["אינה","כאשת","איש"] := by
  simp [married,phrase,words] <;> decide
theorem contrast (p : Person) : married words p ↔ p = «rav» := by
  unfold married phrase
  split <;> simp_all [words] <;> split <;> decide
theorem outcome : (words[6]?,words[13]?) = (some "ואסורה",some "ושריא") ∧
    married words «rav» ∧ ¬ married words «shmuel-(amora)» := by
  rw [contrast,contrast]; decide

end Talmud.YevamaAnalogy
