import VerifiedTalmud.Catalog
/-! 7a:8–9. The flag records that each party holds only the fringe of the garment. Measure the two sides of the held piece in the same unit. Three by three is the amount he treats as given over. -/
namespace Talmud.HoldingTheFringe
open Catalog

def paragraph8 : List String := ["אלא", "מתניתין", "דקתני", "דפלגי", "בהדדי", "ולא", "קתני", "זה", "נוטל", "עד", "מקום", "שידו", "מגעת", "היכי", "משכחת", "לה", "אמר", "רב", "פפא", "דתפיסי", "בכרכשתא"]
def paragraph9 : List String := ["אמר", "רב", "משרשיא", "ש\"מ", "האי", "סודרא", "כיון", "דתפיס", "ביה", "שלש", "על", "שלש", "קרינן", "ביה", "(רות", "ד,", "ז)", "ונתן", "לרעהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev divide (onlyFringes : Bool) := onlyFringes

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 23).take 1 = ["משרשיא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 19).take 2 = ["דתפיסי", "בכרכשתא"]) ∧
    (divide f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 30).take 3 = ["שלש", "על", "שלש"]) ∧
    (w = 3 → h = 3 → w = h ∧ w + h = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HoldingTheFringe
