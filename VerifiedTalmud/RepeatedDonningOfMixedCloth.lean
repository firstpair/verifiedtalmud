import VerifiedTalmud.Catalog
/-! 21a:16. Count one initial violation and then only paired warnings and fresh acts in the sequence described. Duration alone adds nothing. Assume each additional warning precedes a fresh donning, with removal between acts. -/
namespace Talmud.RepeatedDonningOfMixedCloth
open Catalog

def words : List String := ["היה", "לבוש", "בכלאים", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תלבש", "אל", "תלבש", "והוא", "פושט", "ולובש", "חייב", "על", "כל", "אחת", "ואחת"]

abbrev liabilities687 (warnings redonnings : Nat) := 1 + min warnings redonnings

theorem textualCase (w : Nat) :
    ((words.drop 0).take 9 = ["היה", "לבוש", "בכלאים", "כל", "היום", "אינו", "חייב", "אלא", "אחת"]) ∧
    (liabilities687 w 0 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold liabilities687
  omega

theorem consequence (n : Nat) :
    ((words.drop 15).take 8 = ["והוא", "פושט", "ולובש", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (liabilities687 (n+1) (n+1) = liabilities687 n n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold liabilities687
  omega

end Talmud.RepeatedDonningOfMixedCloth
