import VerifiedTalmud.Catalog
/-! 47a:18. Rav Sheshet son of Rav Idi distinguishes two qualifications. On the two-condition reading, omitting the vessel requirement admits a new example exactly when the object is otherwise fit but is no vessel. Testing the effect of omitting each word separately, exactly one omission matters precisely when the object satisfies one qualification and fails the other. -/
namespace Talmud.SheshetAndTheLanguageOfAcquisition
open Catalog

def words : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "כמאן", "כתבינן", "האידנא", "במנא", "דכשר", "למקניא", "ביה", "במנא", "לאפוקי", "מדרב", "ששת", "דאמר", "קונין", "בפירות", "דכשר", "לאפוקי", "מדשמואל", "דאמר", "קונין"]

def both (vessel valid : Bool) := vessel && valid

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 1).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  if p = «rav-sheshet» then decide ((words.drop 15).take 2 = ["מדרב", "ששת"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["מדשמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["במנא", "דכשר", "למקניא", "ביה"] ∧
     (words.drop 13).take 4 = ["במנא", "לאפוקי", "מדרב", "ששת"] ∧
     (words.drop 20).take 3 = ["דכשר", "לאפוקי", "מדשמואל"]) ∧
    (both a b ≠ b ↔ b = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 3 = ["דכשר", "לאפוקי", "מדשמואל"] ∧
     (words.drop 13).take 7 = ["במנא", "לאפוקי", "מדרב", "ששת", "דאמר", "קונין", "בפירות"]) ∧
    (((both a b ≠ a) ↔ both a b = b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SheshetAndTheLanguageOfAcquisition
