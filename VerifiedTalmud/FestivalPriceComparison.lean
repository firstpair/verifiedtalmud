import VerifiedTalmud.Catalog
/-! 27b:12. A relative comparison leaves the price unspecified. -/
namespace Talmud.FestivalPriceComparison
open Catalog

def words : List String := ["גמ׳", "מאי", "אין", "נמנין", "אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "פוסקין", "דמים", "לכתחלה", "על", "הבהמה", "ביו\"ט", "היכי", "עביד", "אמר", "רב", "מביא", "שתי", "בהמות", "ומעמידן", "זו", "אצל", "זו", "ואומר", "זו", "כזו"]

def comparison (p : Person) (x y : Nat) := p = «rav» ∧ x = y
def restriction (p q : Person) := if (p,q) = («rav-yehudah-b-yechezkel»,«shmuel-(amora)») then (words.drop 9).take 3 else []
theorem compatible : restriction «rav-yehudah-b-yechezkel» «shmuel-(amora)» = ["אין","פוסקין","דמים"] ∧ words.drop 28 = ["זו","כזו"] ∧
    comparison «rav» 1 1 ∧ comparison «rav» 2 2 := by
  exact ⟨by decide,by decide,by simp [comparison],by simp [comparison]⟩
theorem undetermined (n : Nat) : ∃ x y, comparison «rav» x y ∧ x ≠ n := by
  exact ⟨n+1,n+1,by simp [comparison],by omega⟩

end Talmud.FestivalPriceComparison
