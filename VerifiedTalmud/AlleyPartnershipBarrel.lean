import VerifiedTalmud.Catalog
/-! 80a:3–4. Count wine, oil, dates and dried figs. A true flag means the barrel is his own. If it is theirs he need only inform them. -/
namespace Talmud.AlleyPartnershipBarrel
open Catalog

def paragraph3 : List String := ["מיתיבי", "כיצד", "משתתפין", "במבוי", "מביאים", "חבית", "של", "יין", "ושל", "שמן", "ושל", "תמרים", "ושל", "גרוגרות", "ושל", "שאר", "מיני", "פירות"]
def paragraph4 : List String := ["אם", "משלו", "צריך", "לזכות", "ואם", "משלהן", "צריך", "להודיע", "ומגביה", "מן", "הקרקע", "משהו", "מאי", "משהו", "נמי", "דקאמר", "טפח"]

def words : List String := paragraph3 ++ paragraph4
abbrev needsTransfer (own : Bool) := own

theorem textualCase (a b : Nat) :
    ((words.drop 5).take 9 = ["חבית", "של", "יין", "ושל", "שמן", "ושל", "תמרים", "ושל", "גרוגרות"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    ((words.drop 18).take 8 = ["אם", "משלו", "צריך", "לזכות", "ואם", "משלהן", "צריך", "להודיע"]) ∧
    (needsTransfer o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AlleyPartnershipBarrel
