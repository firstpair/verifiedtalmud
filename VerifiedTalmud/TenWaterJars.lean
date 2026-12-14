import VerifiedTalmud.Catalog
/-! 72a:5. Use the alternative teaching rather than Shmuel’s reading. Split the ten full jars into two groups of five with common capacity n. Use the jar count in the alternative teaching. Assume disjoint groups from the ten. -/
namespace Talmud.TenWaterJars
open Catalog

def words : List String := ["או", "שתהא", "ממלאה", "ומערה", "לאשפה:", "ותיעביד", "א\"ר", "יהודה", "אמר", "שמואל", "שתמלא", "ונופצת", "במתניתא", "תנא", "שתמלא", "עשרה", "כדי", "מים", "ותערה", "לאשפה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 8 = ["במתניתא", "תנא", "שתמלא", "עשרה", "כדי", "מים", "ותערה", "לאשפה"]) ∧
    (a = 5*n → b = 5*n → a+b = 10*n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 4 = ["שתמלא", "עשרה", "כדי", "מים"]) ∧
    (a+b ≤ 10 → (10-a)-b = 10-(a+b) ∧ a+b+((10-a)-b) = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenWaterJars
