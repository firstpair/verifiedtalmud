import VerifiedTalmud.Catalog
/-! 93a:10. Three are forbidden for their fat and two for their blood. Rav Kahana, or in another version Rav Yehuda, says it; which Rav Kahana is not settled, so he is not named. Spleen, flank and kidneys count for fat; testicles and spinal cord for blood. Each counts as one. -/
namespace Talmud.MembranesFatAndBlood
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "ואיתימא", "רב", "יהודה", "חמשא", "קרמי", "הוו", "תלתא", "משום", "תרבא", "ותרי", "משום", "דמא", "דטחלי", "דכפלי", "ודכוליתא", "משום", "תרבא", "דביעי", "ודמוקרא", "משום", "דמא"]

abbrev forbiddenMembranes (forFat forBlood : Nat) : Nat := forFat + forBlood

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["ואיתימא", "רב", "יהודה"]) else
  false

theorem textualCase (fat blood : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 9 = ["חמשא", "קרמי", "הוו", "תלתא", "משום", "תרבא", "ותרי", "משום", "דמא"]) ∧
    (fat = 3 → blood = 2 → fat + blood = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (spleen flank kidney testes cord : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 5 = ["דטחלי", "דכפלי", "ודכוליתא", "משום", "תרבא"] ∧
     (words.drop 20).take 4 = ["דביעי", "ודמוקרא", "משום", "דמא"]) ∧
    (spleen = 1 → flank = 1 → kidney = 1 → testes = 1 → cord = 1 → forbiddenMembranes (spleen + flank + kidney) (testes + cord) = 5) := by
  refine ⟨by decide, ?_⟩
  unfold forbiddenMembranes
  omega

end Talmud.MembranesFatAndBlood
