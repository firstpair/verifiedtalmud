import VerifiedTalmud.Catalog
/-! 115a:5–7. The reply takes the offering at its proper time under a different designation. That restriction blocks the proposed premature witness. For this reading only, transfer the sin offering rule to the guilt offering by Rabbi Eliezer’s comparison. True selects guilt. -/
namespace Talmud.PrimaryAndDerivativeOutside
open Catalog

def paragraph5 : List String := ["ובמאי", "אילימא", "לשמו", "אשם", "אמאי", "חייב", "אלא", "לאו", "שלא", "לשמו", "לעולם", "בזמנו", "ושלא", "לשמו"]
def paragraph6 : List String := ["ורבי", "אליעזר", "היא", "דאמר", "מקשינן", "אשם", "לחטאת"]
def paragraph7 : List String := ["ותנא", "טפל", "וה\"ה", "עיקר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev reading (time wrong : Bool) := time && wrong
abbrev outside (guilt compared primaryRule : Bool) := if guilt then compared && primaryRule else primaryRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 4 = ["לעולם", "בזמנו", "ושלא", "לשמו"]) ∧
    (reading false w = false ∧ reading true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 7 = ["ורבי", "אליעזר", "היא", "דאמר", "מקשינן", "אשם", "לחטאת"] ∧
     (words.drop 21).take 4 = ["ותנא", "טפל", "וה\"ה", "עיקר"]) ∧
    (outside true true p = outside false true p ∧ outside true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrimaryAndDerivativeOutside
