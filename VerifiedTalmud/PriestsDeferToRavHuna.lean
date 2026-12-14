import VerifiedTalmud.Catalog
/-! 22a:22. Rav Ami and Rav Asi here are the priests of the Land of Israel, so they are taken as Rabbi Ami and Rabbi Asi. Count Rav Ami and Rav Asi. -/
namespace Talmud.PriestsDeferToRavHuna
open Catalog

def words : List String := ["בשלמא", "רב", "הונא", "קרי", "בכהני", "דהא", "אפילו", "רב", "אמי", "ורב", "אסי", "דכהני", "חשיבי", "דארעא", "ישראל", "מיכף", "כייפו", "ליה", "לרב", "הונא", "אלא", "רב", "הא", "איכא", "שמואל", "דכהנא", "הוה", "ודבר", "עליה"]

abbrev priest (p : Person) : Bool := decide (p = «rabbi-ammi») || decide (p = «rabbi-assi») || decide (p = «shmuel-(amora)»)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 18).take 2 = ["לרב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["רב", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 9).take 2 = ["ורב", "אסי"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["אלא", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["שמואל", "דכהנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 8 = ["רב", "אמי", "ורב", "אסי", "דכהני", "חשיבי", "דארעא", "ישראל"]) ∧
    (priest «rabbi-ammi» = true ∧ priest «rabbi-assi» = true ∧ priest «shmuel-(amora)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 5 = ["מיכף", "כייפו", "ליה", "לרב", "הונא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestsDeferToRavHuna
