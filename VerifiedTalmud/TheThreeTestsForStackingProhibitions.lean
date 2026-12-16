import VerifiedTalmud.Catalog
/-! 34a:1. The aligned discussion asks who can account for Rabbi Ḥiyya’s count. The test requires widening the set of forbidden objects, widening the set of forbidden persons, and simultaneous onset. Even granting simultaneous onset, either missing extension defeats this identification. The answer naming a tanna follows separately. -/
namespace Talmud.TheThreeTestsForStackingProhibitions
open Catalog

def words : List String := ["ומאן", "האי", "תנא", "דאית", "ליה", "איסור", "כולל", "ואיסור", "מוסיף", "ואיסור", "בת", "אחת"]

abbrev fits939 (inclusive expanded simultaneous : Bool) := inclusive && expanded && simultaneous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["ומאן", "האי", "תנא"]) else
  false

theorem textualCase (i e s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 12 = ["ומאן", "האי", "תנא", "דאית", "ליה", "איסור", "כולל", "ואיסור", "מוסיף", "ואיסור", "בת", "אחת"]) ∧
    (fits939 i e s = true ↔ i = true ∧ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> cases s <;> decide

theorem consequence (i e : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 7 = ["איסור", "כולל", "ואיסור", "מוסיף", "ואיסור", "בת", "אחת"]) ∧
    (fits939 i e true = false ↔ i = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.TheThreeTestsForStackingProhibitions
