import VerifiedTalmud.Catalog
/-! 25a:26. Take the available extent along a single line in whole cubits. If the extent is already at most four cubits, limiting the permitted distance to four does not shorten it. Compare the projected-enclosure rule with the four-cubit cap. The positive difference beyond four determines the original extent uniquely. -/
namespace Talmud.RavAndTheProjectedRoofEdge
open Catalog

def words : List String := ["רב", "אמר", "מותר", "לטלטל", "בכולה", "אמרינן", "פי", "תקרה", "יורד", "וסותם", "ושמואל", "אמר", "אין", "מטלטלין", "אלא", "בארבע", "אמות", "לא", "אמרי'", "פי", "תקרה", "יורד", "וסותם"]

def reach (closed : Bool) (available : Nat) := if closed then available else min available 4

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["ושמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 3 = ["מותר", "לטלטל", "בכולה"] ∧
     (words.drop 12).take 5 = ["אין", "מטלטלין", "אלא", "בארבע", "אמות"]) ∧
    (reach true n = reach false n ↔ n ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [reach]; omega

theorem consequence (n k : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 4 = ["פי", "תקרה", "יורד", "וסותם"] ∧
     (words.drop 15).take 2 = ["בארבע", "אמות"]) ∧
    (0 < k → (reach true n - reach false n = k ↔ n = k+4)) := by
  refine ⟨by decide, ?_⟩
  simp [reach]; omega

end Talmud.RavAndTheProjectedRoofEdge
