import VerifiedTalmud.Catalog
/-! 33b:18–20. The ordered pair gives the speaker who cites jealousy first and the speaker who cites divine decrees second. Neither reason is attached to an individual in the text. -/
namespace Talmud.NestReasons
open Catalog

def original : List String := ["חד", "אמר", "מפני", "שמטיל", "קנאה", "במעשה", "בראשית", "וחד", "אמר", "מפני", "שעושה", "מדותיו", "של", "הקדוש", "ברוך", "הוא", "רחמים", "ואינן", "אלא", "גזרות"]

def assigns (a b : Person) := a = «rebbi-yose-b-rebbu-abun» ∧ b = «rabbi-yose-b-zevida» ∨ a = «rabbi-yose-b-zevida» ∧ b = «rebbi-yose-b-rebbu-abun»

theorem swap {a b : Person} (h : assigns a b) : assigns b a ∧ a ≠ b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold assigns <;> decide

theorem undecided : assigns «rebbi-yose-b-rebbu-abun» «rabbi-yose-b-zevida» ∧ assigns «rabbi-yose-b-zevida» «rebbi-yose-b-rebbu-abun» ∧ ¬ assigns «rebbi-yose-b-rebbu-abun» «rebbi-yose-b-rebbu-abun» := by
  unfold assigns
  decide

def defense (speaker pupil : Person) (exercise : Prop) :=
  speaker = «rabbah-b-nachmani» ∧ pupil = «abaye» ∧ exercise

theorem exerciseRequired (exercise : Prop) :
    defense «rabbah-b-nachmani» «abaye» exercise ∧ ¬ defense «abaye» «rabbah-b-nachmani» exercise ↔ exercise := by
  have h : «abaye» ≠ «rabbah-b-nachmani» := by decide
  simp [defense, h]

end Talmud.NestReasons
