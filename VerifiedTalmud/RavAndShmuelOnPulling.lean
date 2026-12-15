import VerifiedTalmud.Catalog
/-! 84b:13–14. The flags mark pulling, that the place belongs to the owner, and that the buyer rented the place. In the owner’s domain a clever buyer rents the place. Rav and Shmuel both (תרוייהו) say it: two. -/
namespace Talmud.RavAndShmuelOnPulling
open Catalog

def paragraph13 : List String := ["מאי", "משך", "נמי", "דקתני", "מרה\"ר", "לסימטא", "אי", "הכי", "אימא", "סיפא", "אם", "היה", "פיקח", "שוכר", "את", "מקומן", "ואי", "ברה\"ר", "ממאן", "אגר", "הכי", "קאמר", "ואם", "ברשות", "בעלים", "היא", "אם", "היה", "פיקח", "שוכר", "את", "מקומן"]
def paragraph14 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו"]

def words : List String := paragraph13 ++ paragraph14
abbrev acquires (pulled ownersDomain rented : Bool) : Bool := pulled && (!ownersDomain || rented)
abbrev agree (n : Nat) : Bool := n == 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 32).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 1 = ["ושמואל"]) else
  false

theorem textualCase (p o r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["אם", "היה", "פיקח", "שוכר", "את", "מקומן"]) ∧
    (acquires p o r = true ↔ p = true ∧ (o = false ∨ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 4 = ["רב", "ושמואל", "דאמרי", "תרוייהו"]) ∧
    (agree 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndShmuelOnPulling
