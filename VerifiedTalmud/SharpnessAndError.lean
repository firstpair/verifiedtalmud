import VerifiedTalmud.Catalog
/-! 96b:2–3. Either way the husband would be exempt: borrowing or renting with the owner. The first flag is borrowing; the second renting; the third that the owner is in his service. One rented a cow from a woman and then married her: is he now a borrower or still a renter? The first flag is that he rented first; the second that he married her afterward. -/
namespace Talmud.SharpnessAndError
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "לפום", "חורפא", "שבשתא", "מה", "נפשך", "אי", "שואל", "הוי", "שאלה", "בבעלים", "היא", "אי", "שוכר", "הוי", "שכירות", "בבעלים", "היא"]
def paragraph3 : List String := ["אלא", "כי", "קמיבעיא", "ליה", "לרמי", "בר", "חמא", "דאגר", "מינה", "פרה", "והדר", "נסבה", "שואל", "הוי", "או", "שוכר", "הוי"]

def words : List String := paragraph2 ++ paragraph3
abbrev exempt (borrowed rented : Bool) (withOwner : Bool) : Bool := withOwner && (borrowed || rented)
abbrev askedCase (rentedFirst marriedLater : Bool) : Bool := rentedFirst && marriedLater

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 23).take 3 = ["לרמי", "בר", "חמא"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 5).take 14 = ["מה", "נפשך", "אי", "שואל", "הוי", "שאלה", "בבעלים", "היא", "אי", "שוכר", "הוי", "שכירות", "בבעלים", "היא"]) ∧
    (exempt true r true = true ∧ exempt b true true = true ∧ exempt b r false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 26).take 5 = ["דאגר", "מינה", "פרה", "והדר", "נסבה"]) ∧
    (askedCase true true = true ∧ askedCase false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SharpnessAndError
