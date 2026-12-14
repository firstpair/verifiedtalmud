import VerifiedTalmud.Catalog
/-! 54a:15. A true flag places a locality within Nehardea and its environs, a false flag within the rest of Babylonia. The model has only these two regions. Compare two localities under the same division between Rav and Shmuel. The extent of Nehardea is measured in the passage by its local measure. -/
namespace Talmud.NehardeaCustomBoundary
open Catalog

def words : List String := ["אמר", "להו", "בבל", "וכל", "פרוודהא", "נהוג", "כרב", "אמרו", "ליה", "והא", "לנהרדעא", "נסיבא", "אמר", "להו", "אי", "הכי", "נהרדעא", "וכל", "פרוודהא", "נהוג", "כשמואל", "ועד", "היכא", "נהרדעא", "עד", "היכא", "דסגי", "קבא", "דנהרדעא"]

abbrev followsRav (nehardea : Bool) := !nehardea

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["כרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["כשמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["בבל", "וכל", "פרוודהא", "נהוג", "כרב"]) ∧
    (followsRav n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 5 = ["נהרדעא", "וכל", "פרוודהא", "נהוג", "כשמואל"]) ∧
    (followsRav a ≠ followsRav b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NehardeaCustomBoundary
