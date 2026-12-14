import VerifiedTalmud.Catalog
/-! 73a:1–2. The flags record where he sleeps and where he eats. The other opinion, which follows the place of bread, is the one attributed to Rav. Two thousand cubits are allowed in each direction from where they sleep. -/
namespace Talmud.PlaceOfBreadOrSleep
open Catalog

def paragraph1 : List String := ["מקום", "פיתא", "ושמואל", "אמר", "מקום", "לינה"]
def paragraph2 : List String := ["מיתיבי", "הרועים", "והקייצין", "והבורגנין", "ושומרי", "פירות", "בזמן", "שדרכן", "ללין", "בעיר", "הרי", "הן", "כאנשי", "העיר", "בזמן", "שדרכן", "ללין", "בשדה", "יש", "להם", "אלפים", "לכל", "רוח"]

def words : List String := paragraph1 ++ paragraph2
abbrev dwelling (sleepsThere eatsThere : Bool) := sleepsThere

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["ושמואל", "אמר", "מקום", "לינה"]) ∧
    (dwelling s e = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (r : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 9 = ["בזמן", "שדרכן", "ללין", "בשדה", "יש", "להם", "אלפים", "לכל", "רוח"]) ∧
    (r = 2000 → 2 * r = 4000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlaceOfBreadOrSleep
