import VerifiedTalmud.Catalog
/-! 28a:8–9. The first flag marks the courtyard’s owner, the second that the jugs were put there wrongly. He breaks through to go in and out. Purpose 0 is going out to court, 1 going in for his proofs; the flag marks taking justice into his own hands. Only for these purposes, and not as self-help. -/
namespace Talmud.BreakingJugsToReachTheCourt
open Catalog

def paragraph8 : List String := ["תא", "שמע", "הממלא", "חצר", "חבירו", "כדי", "יין", "וכדי", "שמן", "בעל", "החצר", "משבר", "ויוצא", "משבר", "ונכנס"]
def paragraph9 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "משבר", "ויוצא", "לב\"ד", "משבר", "ונכנס", "להביא", "זכיותיו"]

def words : List String := paragraph8 ++ paragraph9
abbrev breaksThrough (yardOwner wrongfullyFilled : Bool) : Bool := yardOwner && wrongfullyFilled
abbrev purposeOk (purpose : Nat) (justiceForSelf : Bool) : Bool := !justiceForSelf && decide (purpose ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 16).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 4 = ["בעל", "החצר", "משבר", "ויוצא"]) ∧
    (breaksThrough true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 4 = ["משבר", "ונכנס", "להביא", "זכיותיו"]) ∧
    (purposeOk 1 j = !j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BreakingJugsToReachTheCourt
