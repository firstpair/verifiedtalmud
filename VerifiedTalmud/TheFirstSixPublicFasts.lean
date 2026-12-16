import VerifiedTalmud.Catalog
/-! 15b:10. Number the fasts from one. The baraita assigns the first two groups of three to ordinary synagogue prayer. The following paragraph specifies the final seven for taking the ark out. Read the mishna’s special procedure as concerning the final seven. The two procedures then partition the thirteen fasts in the stated schedule. -/
namespace Talmud.TheFirstSixPublicFasts
open Catalog

def words : List String := ["גמ׳", "סדר", "תעניות", "כיצד", "מוציאין", "את", "התיבה", "כו'", "ואפילו", "בקמייתא", "ורמינהו", "שלש", "תעניות", "ראשונות", "ושניות", "נכנסים", "לבית", "הכנסת", "ומתפללין", "כדרך", "שמתפללין", "כל", "השנה", "כולה"]

abbrev early926 (n : Nat) := 1 ≤ n ∧ n ≤ 6
abbrev square926 (n : Nat) := 7 ≤ n ∧ n ≤ 13

theorem textualCase (n : Nat) :
    ((words.drop 8).take 2 = ["ואפילו", "בקמייתא"] ∧
     (words.drop 11).take 4 = ["שלש", "תעניות", "ראשונות", "ושניות"]) ∧
    (early926 n → ¬ square926 n) := by
  refine ⟨by decide, ?_⟩
  unfold early926 square926
  omega

theorem consequence (n : Nat) :
    ((words.drop 15).take 9 = ["נכנסים", "לבית", "הכנסת", "ומתפללין", "כדרך", "שמתפללין", "כל", "השנה", "כולה"]) ∧
    (1 ≤ n → n ≤ 13 → (square926 n ↔ ¬ early926 n)) := by
  refine ⟨by decide, ?_⟩
  unfold square926 early926
  omega

end Talmud.TheFirstSixPublicFasts
