import VerifiedTalmud.Catalog
/-! 90a:3–4. The flag says whether teruma growth; teruma. Nonsacred. -/
namespace Talmud.TitheGrowthsNonsacred
open Catalog

def paragraph3 : List String := ["בשלמא", "תרומה", "אתרומה", "לא", "קשיא", "כאן", "בתרומה", "כאן", "בגידולי", "תרומה", "אלא", "מעשר", "אמעשר", "קשיא"]
def paragraph4 : List String := ["וכי", "תימא", "מעשר", "אמעשר", "נמי", "לא", "קשיא", "כאן", "במעשר", "כאן", "בגידולי", "מעשר", "בשלמא", "גידולי", "תרומה", "תרומה", "אלא", "גידולי", "מעשר", "חולין", "נינהו", "דתנן", "גידולי", "טבל", "וגידולי", "מעשר", "שני", "חולין"]

def words : List String := paragraph3 ++ paragraph4
abbrev sacred4788 (terumaGrowth : Bool) : Bool := terumaGrowth

theorem textualCase  :
    ((words.drop 26).take 4 = ["בשלמא", "גידולי", "תרומה", "תרומה"]) ∧
    (sacred4788 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 5 = ["אלא", "גידולי", "מעשר", "חולין", "נינהו"]) ∧
    (sacred4788 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheGrowthsNonsacred
