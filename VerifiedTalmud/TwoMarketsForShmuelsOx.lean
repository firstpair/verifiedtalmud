import VerifiedTalmud.Catalog
/-! 38a:5. Model which buyers are contemplated at the start of the Festival. Movement limits themselves are left as given. Use residence in the town as the stated limit for the shepherd. -/
namespace Talmud.TwoMarketsForShmuelsOx
open Catalog

def words : List String := ["אמר", "שמואל", "שור", "של", "פטם", "הרי", "הוא", "כרגלי", "כל", "אדם", "שור", "של", "רועה", "הרי", "הוא", "כרגלי", "אותה", "העיר:"]

abbrev anticipated (fattener localBuyer : Bool) := fattener || localBuyer

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (localBuyer : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["שור", "של", "פטם", "הרי", "הוא", "כרגלי", "כל", "אדם"]) ∧
    (anticipated true localBuyer = true) := by
  refine ⟨by decide, ?_⟩
  cases localBuyer <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["שור", "של", "רועה", "הרי", "הוא", "כרגלי", "אותה", "העיר:"]) ∧
    (anticipated true b ≠ anticipated false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoMarketsForShmuelsOx
