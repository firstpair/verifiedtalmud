import VerifiedTalmud.Catalog
import VerifiedTalmud.OppositeBanksAndIndependentAccess
/-! 6a:16. Follow the objection into 6b:1–2. Compare a rule based on giving alone with a rule that asks whether assistance is necessary. Hold the prohibited use and the offer fixed. The reading of Rabbi Natan’s teaching on 6b places the two on opposite banks. Without independent access the two tests agree. -/
namespace Talmud.NatanAndTheExistingAnimal
open Catalog

def words : List String := ["וכי", "אית", "ליה", "לא", "עבר", "משום", "עור", "לא", "תתן", "מכשול", "והתניא", "אמר", "רבי", "נתן"]

abbrev obstacle1367 := Talmud.OppositeBanksAndIndependentAccess.stumbling
abbrev giving1367 := Talmud.OppositeBanksAndIndependentAccess.mereGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 12).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase (independent : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 10 = ["וכי", "אית", "ליה", "לא", "עבר", "משום", "עור", "לא", "תתן", "מכשול"]) ∧
    (giving1367 true true ≠ obstacle1367 true true independent ↔ independent = true) := by
  refine ⟨by decide, ?_⟩
  cases independent <;> decide

theorem consequence (barred offered : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 10).take 4 = ["והתניא", "אמר", "רבי", "נתן"]) ∧
    (obstacle1367 barred offered false = giving1367 barred offered) := by
  refine ⟨by decide, ?_⟩
  cases barred <;> cases offered <;> decide

end Talmud.NatanAndTheExistingAnimal
