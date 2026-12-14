import VerifiedTalmud.Catalog
/-! 39b:1–2. The one who requires three holds the ruling of Rabba bar Rav Huna that what is said before three is no slander, so it will reach the occupant. All hold Rabba bar Rav Huna’s ruling. The flag marks the view that a protest made in the occupant’s absence is valid; the one who says three holds that such a protest is valid and must become known. -/
namespace Talmud.ProtestHeardByThreeIsNoSlander
open Catalog

def paragraph1 : List String := ["לית", "בה", "משום", "לישנא", "בישא", "מ\"ד", "בפני", "שנים", "לית", "ליה", "דרבה", "בר", "רב", "הונא", "ומ\"ד", "בפני", "ג'", "אית", "ליה", "דרבה", "בר", "רב", "הונא"]
def paragraph2 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דרבה", "בר", "רב", "הונא", "והכא", "בהא", "קא", "מיפלגי", "מ\"ד", "בפני", "שנים", "קסבר", "מחאה", "שלא", "בפניו", "לא", "הויא", "מחאה", "ומ\"ד", "בפני", "ג'", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev witnessesNeeded (fearsSlander validInAbsence : Bool) : Nat := if fearsSlander || !validInAbsence then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 17).take 6 = ["אית", "ליה", "דרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 17).take 6 = ["אית", "ליה", "דרבה", "בר", "רב", "הונא"]) ∧
    (witnessesNeeded true true = 3 ∧ witnessesNeeded false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 40).take 6 = ["מחאה", "שלא", "בפניו", "לא", "הויא", "מחאה"]) ∧
    (witnessesNeeded false v = (if v then 2 else 3)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ProtestHeardByThreeIsNoSlander
