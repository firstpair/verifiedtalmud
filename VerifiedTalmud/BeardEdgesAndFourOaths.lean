import VerifiedTalmud.Catalog
/-! 3a:1–2. Each side of the face has two edges and one more is below; the abbrev adds the two sides and the bottom. The Gemara compares the beard, one prohibition with several liabilities, to the oaths: two basic oaths, each with a variant, give four. The abbrev doubles the basic count. -/
namespace Talmud.BeardEdgesAndFourOaths
open Catalog

def paragraph1 : List String := ["ועל", "הזקן", "שתים", "מיכן", "ושתים", "מיכן", "ואחת", "מלמטה"]
def paragraph2 : List String := ["חדא", "דמיחייב", "עלה", "תרתי", "תנא", "שבועות", "שתים", "שהן", "ארבע"]

def words : List String := paragraph1 ++ paragraph2
abbrev corners (side bottom : Nat) : Nat := side + side + bottom
abbrev oathForms (basic : Nat) : Nat := basic * 2

theorem textualCase  :
    ((words.drop 2).take 6 = ["שתים", "מיכן", "ושתים", "מיכן", "ואחת", "מלמטה"]) ∧
    (corners 2 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["שבועות", "שתים", "שהן", "ארבע"]) ∧
    (oathForms 2 = 4 ∧ corners 2 1 ≠ oathForms 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeardEdgesAndFourOaths
