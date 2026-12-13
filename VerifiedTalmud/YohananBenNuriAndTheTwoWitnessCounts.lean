import VerifiedTalmud.Catalog
/-! 89a:4. Treat the two counts as textual alternatives. Together they name exactly the integers from two through three, without setting an upper legal limit on witnesses. Among the counts named in this analogy only three can lose a member and still equal one of the two numbers. This checks the arithmetic of the example alone. -/
namespace Talmud.YohananBenNuriAndTheTwoWitnessCounts
open Catalog

def words : List String := ["אמר", "לו", "רבי", "יוחנן", "בן", "נורי", "א\"כ", "לא", "הנחת", "בת", "לאברהם", "אבינו", "שיושבת", "תחת", "בעלה", "והתורה", "אמרה", "(דברים", "כד,", "א)", "כי", "מצא", "בה", "ערות", "דבר", "ולהלן", "הוא", "אומר", "(דברים", "יט,", "טו)", "על", "פי", "שנים", "עדים", "או", "על", "פי", "שלשה", "עדים", "יקום", "דבר", "מה", "להלן", "דבר", "ברור", "אף", "כאן", "דבר", "ברור:"]

def cited (n : Nat) := n = 2 ∨ n = 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 3).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «abraham» then decide ((words.drop 10).take 1 = ["לאברהם"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 31).take 4 = ["על", "פי", "שנים", "עדים"] ∧
     (words.drop 35).take 5 = ["או", "על", "פי", "שלשה", "עדים"] ∧
     (words.drop 40).take 2 = ["יקום", "דבר"]) ∧
    (cited n ↔ 2 ≤ n ∧ n ≤ 3) := by
  refine ⟨by decide, ?_⟩
  unfold cited
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 42).take 4 = ["מה", "להלן", "דבר", "ברור"] ∧
     (words.drop 46).take 4 = ["אף", "כאן", "דבר", "ברור:"]) ∧
    (cited n ∧ cited (n - 1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold cited
  omega

end Talmud.YohananBenNuriAndTheTwoWitnessCounts
