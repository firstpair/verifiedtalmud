import VerifiedTalmud.Catalog
/-! 70a:12–13. Yes, their wives and slaves eat; the flags mark a wife and a priest with crushed or severed organs. He and his slaves eat, but his wives do not. -/
namespace Talmud.WivesOfTheWounded
open Catalog

def paragraph12 : List String := ["מתני׳", "הערל", "וכל", "הטמאים", "לא", "יאכלו", "בתרומה", "נשיהן", "ועבדיהן", "יאכלו", "בתרומה"]
def paragraph13 : List String := ["פצוע", "דכא", "וכרות", "שפכה", "הן", "ועבדיהן", "יאכלו", "ונשיהן", "לא", "יאכלו", "ואם", "לא", "ידעה", "משנעשה", "פצוע", "דכא", "וכרות", "שפכה", "הרי", "אלו", "יאכלו"]

def words : List String := paragraph12 ++ paragraph13
abbrev eats (wife wounded : Bool) : Bool := !(wife && wounded)

theorem textualCase (w : Bool) :
    ((words.drop 7).take 4 = ["נשיהן", "ועבדיהן", "יאכלו", "בתרומה"]) ∧
    (eats w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    ((words.drop 15).take 6 = ["הן", "ועבדיהן", "יאכלו", "ונשיהן", "לא", "יאכלו"]) ∧
    (eats true true = false ∧ eats false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WivesOfTheWounded
