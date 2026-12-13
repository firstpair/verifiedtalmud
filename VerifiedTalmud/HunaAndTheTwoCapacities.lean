import VerifiedTalmud.Catalog
/-! 95b:12–14. One complete pair uses one place on the head and one on the arm. If the head accommodates two, a second pair is possible exactly when there are at least two arm positions as well. This concerns space alone. An extra arm position increases the number of complete pairs precisely when arm space was the limiting factor. The increase is then exactly one. -/
namespace Talmud.HunaAndTheTwoCapacities
open Catalog

def paragraph12 : List String := ["אי", "הכי", "זוג", "אחד", "נמי", "אין", "טפי", "לא", "אמר", "רב", "שמואל", "בר", "רב", "יצחק", "מקום", "יש", "בראש", "להניח", "בו", "שתי", "תפילין"]
def paragraph13 : List String := ["הניחא", "דראש", "דיד", "מאי", "איכא", "למימר"]
def paragraph14 : List String := ["כדרב", "הונא", "דאמר", "רב", "הונא", "פעמים", "שאדם", "בא", "מן", "השדה", "וחבילתו", "על", "ראשו", "ומסלקן", "מראשו", "וקושרן", "בזרועו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
def pairs (head arm : Nat) := min head arm

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 30).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 7 = ["מקום", "יש", "בראש", "להניח", "בו", "שתי", "תפילין"] ∧
     (words.drop 21).take 6 = ["הניחא", "דראש", "דיד", "מאי", "איכא", "למימר"]) ∧
    (pairs 2 a = 2 ↔ 2 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold pairs
  omega

theorem consequence (h a : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 42).take 2 = ["וקושרן", "בזרועו"] ∧
     (words.drop 21).take 6 = ["הניחא", "דראש", "דיד", "מאי", "איכא", "למימר"]) ∧
    ((pairs h (a+1) = pairs h a+1 ↔ a < h) ∧ pairs h (a+1) ≤ pairs h a+1) := by
  refine ⟨by decide, ?_⟩
  unfold pairs
  omega

end Talmud.HunaAndTheTwoCapacities
