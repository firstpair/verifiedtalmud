import VerifiedTalmud.Catalog
/-! 44b:2–3. The ordered pair records the judgment concerning the ox and the ransom obligation. In the baraita supporting Shmuel the former tracks intent and the latter prior warning. Compare the four combinations in the baraita, with other facts fixed. -/
namespace Talmud.ShmuelOxOutcomeMatrix
open Catalog

def paragraph2 : List String := ["תניא", "כוותיה", "דשמואל", "ותיובתא", "דרב", "יש", "חייב", "במיתה", "ובכופר", "ויש", "חייב", "בכופר", "ופטור", "ממיתה", "ויש", "חייב", "במיתה", "ופטור", "מן", "הכופר", "ויש", "פטור", "מזה", "ומזה"]
def paragraph3 : List String := ["הא", "כיצד", "מועד", "בכוונה", "חייב", "במיתה", "ובכופר", "מועד", "שלא", "בכוונה", "חייב", "בכופר", "ופטור", "ממיתה", "תם", "בכוונה", "חייב", "במיתה", "ופטור", "מכופר", "תם", "שלא", "בכוונה", "פטור", "מזה", "ומזה"]

def words : List String := paragraph2 ++ paragraph3
abbrev judgment (forewarned intentional : Bool) := (intentional, forewarned)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["דשמואל"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["דרב"]) else
  false

theorem textualCase (f i g j : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 5 = ["מועד", "בכוונה", "חייב", "במיתה", "ובכופר"] ∧
     (words.drop 44).take 6 = ["תם", "שלא", "בכוונה", "פטור", "מזה", "ומזה"]) ∧
    (judgment f i = judgment g j ↔ f = g ∧ i = j) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> cases g <;> cases j <;> decide

theorem consequence (f i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 7 = ["מועד", "שלא", "בכוונה", "חייב", "בכופר", "ופטור", "ממיתה"] ∧
     (words.drop 38).take 6 = ["תם", "בכוונה", "חייב", "במיתה", "ופטור", "מכופר"]) ∧
    ((judgment f i).1 ≠ (judgment f i).2 ↔ (f = true ∧ i = false) ∨ (f = false ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

end Talmud.ShmuelOxOutcomeMatrix
