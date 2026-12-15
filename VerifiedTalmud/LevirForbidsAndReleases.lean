import VerifiedTalmud.Catalog
/-! 14a:7–9. The inputs name who forbids and who releases. The levir forbids her and the levir releases her, just as a husband does. The first flag marks a married woman, the second ḥalitza. A document cuts her off, nothing else, so ḥalitza does not release her. -/
namespace Talmud.LevirForbidsAndReleases
open Catalog

def paragraph7 : List String := ["מה", "לאשת", "איש", "שכן", "יוצאה", "בגט", "תאמר", "בזו", "שאינה", "יוצאה", "בגט", "הא", "נמי", "יוצאה", "בחליצה"]
def paragraph8 : List String := ["אלא", "מה", "לאשת", "איש", "שכן", "אוסרה", "מתירה", "אמר", "רב", "אשי", "הא", "נמי", "אוסרה", "מתירה", "יבם", "אוסרה", "יבם", "שרי", "לה"]
def paragraph9 : List String := ["ותהא", "אשת", "איש", "יוצאה", "בחליצה", "מק\"ו", "ומה", "יבמה", "שאינה", "יוצאה", "בגט", "יוצאה", "בחליצה", "זו", "שיוצאה", "בגט", "אינו", "דין", "שיוצאה", "בחליצה", "אמר", "קרא", "(דברים", "כד,", "א)", "ספר", "כריתות", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev sameReleases (forbidder releaser : Nat) : Bool := forbidder == releaser
abbrev releasedBy (marriedWoman halitza : Bool) : Bool := !(marriedWoman && halitza)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 22).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 29).take 5 = ["יבם", "אוסרה", "יבם", "שרי", "לה"]) ∧
    (sameReleases 1 1 = true ∧ sameReleases 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 61).take 6 = ["ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]) ∧
    (releasedBy true true = false ∧ releasedBy false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LevirForbidsAndReleases
