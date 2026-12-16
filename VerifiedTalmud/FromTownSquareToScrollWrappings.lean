import VerifiedTalmud.Catalog
/-! 25b:20. Number the square, synagogue, ark and wrappings from zero through three. Each named transaction moves up one rank. Model strict increases in sanctity, with the prohibition of reversal continued on 26a. Two successive upgrades preclude a return by another upgrade. -/
namespace Talmud.FromTownSquareToScrollWrappings
open Catalog

def words : List String := ["מתני׳", "בני", "העיר", "שמכרו", "רחובה", "של", "עיר", "לוקחין", "בדמיו", "בית", "הכנסת", "בית", "הכנסת", "לוקחין", "תיבה", "תיבה", "לוקחין", "מטפחות", "מטפחות"]

abbrev advance147 (sold bought : Nat) := sold < bought

theorem textualCase  :
    ((words.drop 3).take 8 = ["שמכרו", "רחובה", "של", "עיר", "לוקחין", "בדמיו", "בית", "הכנסת"] ∧
     (words.drop 11).take 4 = ["בית", "הכנסת", "לוקחין", "תיבה"] ∧
     (words.drop 15).take 3 = ["תיבה", "לוקחין", "מטפחות"]) ∧
    (advance147 0 1 ∧ advance147 1 2 ∧ advance147 2 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    ((words.drop 11).take 4 = ["בית", "הכנסת", "לוקחין", "תיבה"] ∧
     (words.drop 15).take 3 = ["תיבה", "לוקחין", "מטפחות"]) ∧
    (advance147 a b → advance147 b c → advance147 a c ∧ ¬ advance147 c a) := by
  refine ⟨by decide, ?_⟩
  unfold advance147; omega

end Talmud.FromTownSquareToScrollWrappings
