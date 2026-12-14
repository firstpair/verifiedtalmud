import VerifiedTalmud.Catalog
/-! 135a:10. Each flag says whether that teacher presents the rule as agreed by both houses. The passage suggests he may be saying that the houses did not disagree. The model compares only the two presentations. -/
namespace Talmud.KapparRedundancyTest
open Catalog

def words : List String := ["ודילמא", "ת\"ק", "דברי", "הכל", "אין", "מחללין", "קאמר", "אם", "כן", "רבי", "אליעזר", "הקפר", "טעמא", "דב\"ש", "אתא", "לאשמעינן", "דילמא", "ה\"ק", "לא", "נחלקו", "ב\"ש", "וב\"ה", "בדבר", "זה:"]

abbrev agrees (firstUniversal kapparUniversal : Bool) := firstUniversal == kapparUniversal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 10).take 2 = ["אליעזר", "הקפר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 2).take 5 = ["דברי", "הכל", "אין", "מחללין", "קאמר"]) ∧
    (agrees true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 18).take 2 = ["לא", "נחלקו"] ∧
     (words.drop 22).take 2 = ["בדבר", "זה:"]) ∧
    (agrees a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KapparRedundancyTest
