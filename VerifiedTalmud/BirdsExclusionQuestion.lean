import VerifiedTalmud.Catalog
/-! 85b:7. The flag records whether the disqualification extends to birds. The verse cited excludes such animals among cattle. Apply the open question to each bird separately. -/
namespace Talmud.BirdsExclusionQuestion
open Catalog

def words : List String := ["בעי", "רבי", "ירמיה", "יש", "נרבע", "בעופות", "או", "אין", "נרבע", "בעופות", "מי", "אמר", "מן", "הבהמה", "להוציא", "את", "הרובע", "והנרבע"]

abbrev excluded (appliesToBirds : Bool) := appliesToBirds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 7 = ["יש", "נרבע", "בעופות", "או", "אין", "נרבע", "בעופות"]) ∧
    (excluded a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 12).take 6 = ["מן", "הבהמה", "להוציא", "את", "הרובע", "והנרבע"]) ∧
    ((excluded a || excluded b) = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BirdsExclusionQuestion
