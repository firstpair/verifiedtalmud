import VerifiedTalmud.Catalog
/-! 95b:18. Fix the described entry and consumption. The altar flag distinguishes reserved portions from ordinary meat. The supplied paragraph contains only the question. Show that either answer is consistent with the case description alone. -/
namespace Talmud.TheScopeOfRavYosefsPaschalQuestion
open Catalog

def words : List String := ["בעי", "רב", "יוסף", "דחקו", "טמאי", "מתים", "ואכלו", "אימורי", "פסח", "הבא", "בטומאה"]

abbrev inCase (corpse altar communal : Bool) := corpse && altar && communal

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 11 = ["בעי", "רב", "יוסף", "דחקו", "טמאי", "מתים", "ואכלו", "אימורי", "פסח", "הבא", "בטומאה"]) ∧
    (inCase true a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 4 = ["אימורי", "פסח", "הבא", "בטומאה"]) ∧
    (∀ answer : Bool, ∃ ruling : Bool → Bool, ruling (inCase true true true) = answer) := by
  refine ⟨by decide, ?_⟩
  intro answer; exact ⟨fun _ => answer, rfl⟩

end Talmud.TheScopeOfRavYosefsPaschalQuestion
