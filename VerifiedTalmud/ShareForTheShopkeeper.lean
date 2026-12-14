import VerifiedTalmud.Catalog
/-! 82b:19–21. Let the measure be three equal parts. Let the measure be two equal parts, one of which goes to the shopkeeper. -/
namespace Talmud.ShareForTheShopkeeper
open Catalog

def paragraph19 : List String := ["א\"ר", "חסדא", "צא", "מהן", "שליש", "לחנוני"]
def paragraph20 : List String := ["ואכתי", "למר", "תשעה", "ולמר", "שית"]
def paragraph21 : List String := ["[אלא", "כאידך]", "דרב", "חסדא", "דאמר", "צא", "מהן", "מחצה", "לחנוני"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 13).take 3 = ["דרב", "חסדא", "דאמר"]) else
  false

theorem textualCase (total k : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 4 = ["צא", "מהן", "שליש", "לחנוני"]) ∧
    (total = 3 * k → total - k = 2 * k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total k : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 4 = ["צא", "מהן", "מחצה", "לחנוני"]) ∧
    (total = 2 * k → total - k = k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShareForTheShopkeeper
