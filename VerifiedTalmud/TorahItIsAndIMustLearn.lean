import VerifiedTalmud.Catalog
/-! 62a:3. The student lay beneath Rav’s bed; Rav told him to leave, since it is not proper conduct. The student, plain Rav Kahana, is left unnamed. He answered that this too is Torah and he must learn it. -/
namespace Talmud.TorahItIsAndIMustLearn
open Catalog

def words : List String := ["רב", "כהנא", "על", "גנא", "תותיה", "פורייה", "דרב", "שמעיה", "דשח", "ושחק", "ועשה", "צרכיו", "אמר", "ליה", "דמי", "פומיה", "דאבא", "כדלא", "שריף", "תבשילא", "א\"ל", "כהנא", "הכא", "את", "פוק", "דלאו", "אורח", "ארעא", "אמר", "לו", "תורה", "היא", "וללמוד", "אני", "צריך"]

abbrev properConduct (lyingUnderBed : Bool) : Bool := !lyingUnderBed
abbrev claimsTorah (toLearn : Bool) : Bool := toLearn

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 24).take 4 = ["פוק", "דלאו", "אורח", "ארעא"]) ∧
    (properConduct true = false ∧ properConduct false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 30).take 5 = ["תורה", "היא", "וללמוד", "אני", "צריך"]) ∧
    (claimsTorah true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahItIsAndIMustLearn
