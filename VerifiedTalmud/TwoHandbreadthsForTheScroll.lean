import VerifiedTalmud.Catalog
/-! 14a:10–11. The flags mark the restriction “nothing” and the restriction “except”. A restriction after a restriction amplifies, here to include the scroll lying in the Ark. left counts handbreadths. The Ark is nine wide, the tablets take six, and the two walls take half a handbreadth each, leaving two. -/
namespace Talmud.TwoHandbreadthsForTheScroll
open Catalog

def paragraph10 : List String := ["שנאמר", "(מלכים", "א", "ח,", "ט)", "אין", "בארון", "רק", "שני", "לוחות", "האבנים", "אשר", "הניח", "שם", "משה", "[וגו']", "מאי", "אין", "בארון", "רק", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות", "ס\"ת", "שמונח", "בארון"]
def paragraph11 : List String := ["פירנסת", "ארון", "לארכו", "צא", "ופרנס", "ארון", "לרחבו", "כמה", "לוחות", "אוכלות", "בארון", "ששה", "טפחים", "נשתיירו", "שם", "שלשה", "טפחים", "צא", "מהן", "טפח", "חציו", "לכותל", "זה", "וחציו", "לכותל", "זה", "נשתיירו", "שם", "שני", "טפחים", "שלא", "יהא", "ספר", "תורה", "נכנס", "ויוצא", "כשהוא", "דחוק", "דברי", "ר\"מ"]

def words : List String := paragraph10 ++ paragraph11
abbrev amplifies (firstRestriction secondRestriction : Bool) : Bool := firstRestriction && secondRestriction
abbrev arkWidth : Nat := 9
abbrev tabletsWidth : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 11).take 4 = ["אשר", "הניח", "שם", "משה"]) else
  if p = «rabbi-meir» then decide ((words.drop 69).take 3 = ["דחוק", "דברי", "ר\"מ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 6 = ["ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]) ∧
    (amplifies true true = true ∧ amplifies false r = false ∧ amplifies r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (left : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 58).take 4 = ["נשתיירו", "שם", "שני", "טפחים"]) ∧
    (left = arkWidth - tabletsWidth - 1 → left = 2) := by
  refine ⟨by decide, ?_⟩
  unfold arkWidth tabletsWidth
  omega

end Talmud.TwoHandbreadthsForTheScroll
