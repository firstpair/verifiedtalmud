import VerifiedTalmud.Catalog
/-! 13b:8. For the same number of beings the later total is two thirds of the earlier one, with a reduction of two wings per being. The arithmetic models the proposed distinction of periods. If the numbers of beings can differ, the six-wing and four-wing totals coincide exactly for two and three times a common integer. Thus the totals need not distinguish the period. -/
namespace Talmud.FourWingsAndSixInTheTwoVisions
open Catalog

def words : List String := ["כתוב", "אחד", "אומר", "(ישעיהו", "ו,", "ב)", "שש", "כנפים", "שש", "כנפים", "לאחד", "וכתוב", "אחד", "אומר", "(יחזקאל", "א,", "ו)", "וארבעה", "פנים", "לאחת", "וארבע", "כנפים", "לאחת", "להם", "לא", "קשיא", "כאן", "בזמן", "שבהמ\"ק", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים", "כביכול", "שנתמעטו", "כנפי", "החיות"]

def wings (standing : Bool) (n : Nat) := if standing then 6*n else 4*n

theorem textualCase (n : Nat) :
    ((words.drop 6).take 5 = ["שש", "כנפים", "שש", "כנפים", "לאחד"] ∧
     (words.drop 20).take 4 = ["וארבע", "כנפים", "לאחת", "להם"] ∧
     (words.drop 36).take 4 = ["כביכול", "שנתמעטו", "כנפי", "החיות"]) ∧
    (wings true n - wings false n = 2*n ∧ 3*wings false n = 2*wings true n) := by
  refine ⟨by decide, ?_⟩
  simp [wings]; omega

theorem consequence (n m : Nat) :
    ((words.drop 26).take 4 = ["כאן", "בזמן", "שבהמ\"ק", "קיים"] ∧
     (words.drop 30).take 6 = ["כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]) ∧
    (wings true n = wings false m ↔ ∃ k, n = 2*k ∧ m = 3*k) := by
  refine ⟨by decide, ?_⟩
  simp only [wings, ite_true, Bool.false_eq_true, ite_false]; constructor
  · intro h; exact ⟨n/2,by omega,by omega⟩
  · rintro ⟨k,h,g⟩; omega

end Talmud.FourWingsAndSixInTheTwoVisions
