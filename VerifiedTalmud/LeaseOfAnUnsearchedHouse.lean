import VerifiedTalmud.Catalog
/-! 4b:6–7. The first flag marks a tenant glad to do the mitzva, the second a place where searchers are paid. One glad to do it gains, so it is not a mistaken transaction. The flag marks a place where searchers are paid. Even there a person is glad to perform a mitzva with his money. -/
namespace Talmud.LeaseOfAnUnsearchedHouse
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "המשכיר", "בית", "לחבירו", "בחזקת", "בדוק", "ומצאו", "שאינו", "בדוק", "מהו", "מי", "הוי", "כמקח", "טעות", "או", "לא"]
def paragraph7 : List String := ["תא", "שמע", "דאמר", "אביי", "לא", "מיבעיא", "באתרא", "דלא", "יהבי", "אגרא", "ובדקו", "דניחא", "ליה", "לאיניש", "לקיומי", "מצוה", "בגופיה", "אלא", "אפילו", "באתרא", "דיהבי", "אגרא", "ובדקו", "דניחא", "ליה", "לאיניש", "לקיומי", "מצוה", "בממוניה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mistakenSale (wantsMitzva paidSearch : Bool) : Bool := !wantsMitzva
abbrev pleased (paysWage : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 2 = ["דאמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["מי", "הוי", "כמקח", "טעות", "או", "לא"]) ∧
    (mistakenSale true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 40).take 6 = ["דניחא", "ליה", "לאיניש", "לקיומי", "מצוה", "בממוניה:"]) ∧
    (pleased w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LeaseOfAnUnsearchedHouse
