import VerifiedTalmud.Catalog
/-! 5b:7. In Rabbi Shimon ben Elazar’s comparison, six tribes require a majority by population, whereas seven suffice without one. The two counts differ precisely when at most half the community is represented. At six tribes, adding one participant first reaches a majority when the previous count was half the population rounded down. This covers both odd and even totals. -/
namespace Talmud.SixTribesAndSevenTribes
open Catalog

def words : List String := ["אמרי", "הכא", "במאי", "עסקינן", "כגון", "שחטאו", "ששה", "שבטים", "והן", "רובן", "של", "קהל", "ורבי", "שמעון", "בן", "אלעזר", "היא", "דתניא", "ר\"ש", "בן", "אלעזר", "אומר", "משמו", "חטאו", "ששה", "והן", "רובו", "של", "קהל", "או", "שבעה", "אף", "על", "פי", "שאינן", "רובו", "של", "קהל", "מביאין", "פר"]

def requiresBull (tribes members total : Nat) := 7 ≤ tribes ∨ (tribes = 6 ∧ total < 2*members)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 12).take 4 = ["ורבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (m n : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 23).take 17 = ["חטאו", "ששה", "והן", "רובו", "של", "קהל", "או", "שבעה", "אף", "על", "פי", "שאינן", "רובו", "של", "קהל", "מביאין", "פר"]) ∧
    ((requiresBull 7 m n ∧ ¬ requiresBull 6 m n) ↔ 2*m ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold requiresBull
  omega

theorem consequence (m n : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 8 = ["כגון", "שחטאו", "ששה", "שבטים", "והן", "רובן", "של", "קהל"] ∧
     (words.drop 23).take 6 = ["חטאו", "ששה", "והן", "רובו", "של", "קהל"]) ∧
    ((¬ requiresBull 6 m n ∧ requiresBull 6 (m+1) n) ↔ m = n / 2) := by
  refine ⟨by decide, ?_⟩
  unfold requiresBull
  omega

end Talmud.SixTribesAndSevenTribes
