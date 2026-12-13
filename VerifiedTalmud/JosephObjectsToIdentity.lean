import VerifiedTalmud.Catalog
/-! 63b:6. A pure garter and an impure ornament cannot be identical if the identification preserves the stated purity status. Sharing a location is compatible with distinct purity statuses. A pair of records with the same position and opposite statuses witnesses the gap in an identification by placement. -/
namespace Talmud.JosephObjectsToIdentity
open Catalog

def words : List String := ["מתיב", "רב", "יוסף", "בירית", "טהורה", "ויוצא", "בה", "בשבת", "ואילו", "אצעדה", "טמאה", "היא"]

def sameStatus (a b : Bool) := a = b

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (g o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "יוסף", "בירית", "טהורה"] ∧
     (words.drop 8).take 4 = ["ואילו", "אצעדה", "טמאה", "היא"]) ∧
    (sameStatus g o → g = false → o = true → False) := by
  refine ⟨by decide, ?_⟩
  unfold sameStatus
  rintro rfl rfl h
  contradiction

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 5 = ["בירית", "טהורה", "ויוצא", "בה", "בשבת"] ∧
     (words.drop 8).take 4 = ["ואילו", "אצעדה", "טמאה", "היא"]) ∧
    (∀ loc : Nat, (loc,false).1 = (loc,true).1 ∧ ¬sameStatus (loc,false).2 (loc,true).2) := by
  refine ⟨by decide, ?_⟩
  intro loc
  simp [sameStatus]

end Talmud.JosephObjectsToIdentity
