import VerifiedTalmud.Catalog
/-! 55b:1. The discussion links Rabbi Natan’s agreement with Rabbi Shimon Shezuri to assessment of circumstances and hence to the proposed attribution in the dispute about Rabbi Elazar ben Azarya. Model the edition’s specific concession when the separated tithe portion is mixed back and the seller confirms prior separation. Use the aligned explanation’s alternative of selling the whole lot to a priest at a discount. The potential loss is positive precisely at a lower price. This quantifies the example without making loss alone a rule of credibility. -/
namespace Talmud.AssessingTheSellerInDemai
open Catalog

def words : List String := ["ובתרומת", "מעשר", "של", "דמאי"]
def context55ap10 : List String := ["תסתיים", "דר'", "נתן", "הוא", "דאמר", "הלכה", "כר'", "אלעזר", "בן", "עזריה", "דשמעי'", "ליה", "לרבי", "נתן", "דאזיל", "בתר", "אומדנא", "דאמר", "רבי", "נתן", "הלכה", "כרבי", "שמעון", "שזורי", "במסוכן"]


def rely (doubtful mixed affirmative : Bool) := doubtful && mixed && affirmative
def loss (ordinary priestOnly : Nat) := ordinary - priestOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context55ap10.drop 17).take 3 = ["דאמר", "רבי", "נתן"]) else
  if p = «rabbi-shimon-shezuri» then decide ((context55ap10.drop 21).take 3 = ["כרבי", "שמעון", "שזורי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context55ap10.drop 7).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem secondCase (d m : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (context55ap10.drop 14).take 3 = ["דאזיל", "בתר", "אומדנא"] ∧
     (words.drop 0).take 4 = ["ובתרומת", "מעשר", "של", "דמאי"]) ∧
    (rely d m true ≠ rely d m false ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem stakes (o p : Nat) :
    ((words.drop 0).take 4 = ["ובתרומת", "מעשר", "של", "דמאי"]) ∧
    ((0 < loss o p ↔ p < o) ∧ min o p + loss o p = o) := by
  refine ⟨by decide, ?_⟩
  unfold loss
  omega

end Talmud.AssessingTheSellerInDemai
