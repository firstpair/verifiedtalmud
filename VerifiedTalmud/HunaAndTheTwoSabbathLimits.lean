import VerifiedTalmud.Catalog
/-! 52a:6–8. Place the two houses on a straight line two equal travel limits apart. A point no farther than one limit from either house must be exactly at the midpoint. This calculation addresses distance only. In the two-house geometry of Huna’s explanation, a move in the positive direction from the common point violates at least one bound. It does not determine anyone’s legal place of residence. -/
namespace Talmud.HunaAndTheTwoSabbathLimits
open Catalog

def paragraph6 : List String := ["מתני׳", "מי", "שיצא", "לילך", "בעיר", "שמערבין", "בה", "והחזירו", "חבירו", "הוא", "מותר", "לילך", "וכל", "בני", "העיר", "אסורין", "דברי", "רבי", "יהודה"]
def paragraph7 : List String := ["ר\"מ", "אומר", "כל", "שהוא", "יכול", "לערב", "ולא", "עירב", "הרי", "זה", "חמר", "גמל:"]
def paragraph8 : List String := ["גמ׳", "מאי", "שנא", "איהו", "ומאי", "שנא", "אינהו", "אמר", "רב", "הונא", "הכא", "במאי", "עסקינן", "כגון", "שיש", "לו", "שני", "בתים", "וביניהן", "שני", "תחומי", "שבת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def shared (x limit : Nat) := x ≤ limit ∧ 2*limit ≤ x + limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["ר\"מ"]) else
  if p = «rav-huna» then decide ((words.drop 39).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (x d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 47).take 2 = ["שני", "בתים"] ∧
     (words.drop 49).take 4 = ["וביניהן", "שני", "תחומי", "שבת"]) ∧
    (shared x d ↔ x = d) := by
  refine ⟨by decide, ?_⟩
  unfold shared
  omega

theorem consequence (x d k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 3 = ["הוא", "מותר", "לילך"] ∧
     (words.drop 12).take 4 = ["וכל", "בני", "העיר", "אסורין"] ∧
     (words.drop 50).take 3 = ["שני", "תחומי", "שבת"]) ∧
    (shared x d → (shared (x+k) d ↔ k = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold shared
  omega

end Talmud.HunaAndTheTwoSabbathLimits
