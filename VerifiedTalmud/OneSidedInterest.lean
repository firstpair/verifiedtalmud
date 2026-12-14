import VerifiedTalmud.Catalog
/-! 27b:7–8. Rabbi Yoḥanan explains the Mishnah’s conditional sale by this principle. The tannaim are abbreviated in the text and are not linked. The flag marks that the buyer eats the produce. -/
namespace Talmud.OneSidedInterest
open Catalog

def paragraph7 : List String := ["א\"ר", "יוחנן", "ר\"מ", "בשיטת", "ר\"י", "אמרה", "דאמר", "צד", "אחד", "ברבית", "מותר"]
def paragraph8 : List String := ["דתניא", "הרי", "שהיה", "נושה", "בחבירו", "מנה", "ועשה", "לו", "שדהו", "מכר", "בזמן", "שמוכר", "אוכל", "פירות", "מותר", "לוקח", "אוכל", "פירות", "אסור"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (certainInterest : Bool) := !certainInterest
abbrev firstView (buyerEatsProduce : Bool) := !buyerEatsProduce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["צד", "אחד", "ברבית", "מותר"]) ∧
    (permitted c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 7 = ["אוכל", "פירות", "מותר", "לוקח", "אוכל", "פירות", "אסור"]) ∧
    (firstView b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OneSidedInterest
