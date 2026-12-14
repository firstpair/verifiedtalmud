import VerifiedTalmud.Catalog
/-! 19a:19–20. Each of the two plural words counts as two. Black is red that has deteriorated, so it adds no kind of its own. -/
namespace Talmud.FourBloodsFromTwoWords
open Catalog

def paragraph19 : List String := ["א\"ר", "אבהו", "אמר", "קרא", "(ויקרא", "יב,", "ז)", "דמיה", "(ויקרא", "כ,", "יח)", "דמיה", "הרי", "כאן", "ארבעה"]
def paragraph20 : List String := ["והא", "אנן", "חמשה", "תנן", "אמר", "רבי", "חנינא", "שחור", "אדום", "הוא", "אלא", "שלקה"]

def words : List String := paragraph19 ++ paragraph20


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 4 = ["דמיה", "הרי", "כאן", "ארבעה"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (listed : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 22).take 5 = ["שחור", "אדום", "הוא", "אלא", "שלקה"]) ∧
    (listed = 5 → listed - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourBloodsFromTwoWords
