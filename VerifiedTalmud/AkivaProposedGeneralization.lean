import VerifiedTalmud.Catalog
/-! 44b:17. The same proposed extension to all prohibitions follows two different uses of the verse. This counts the proposals without treating the second as accepted. Locate both parallel conclusions four words after the respective occurrences of the scriptural term. -/
namespace Talmud.AkivaProposedGeneralization
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "מדרבנן", "נשמע", "לרבי", "עקיבא", "מי", "לא", "אמרי", "רבנן", "משרת", "ליתן", "טעם", "כעיקר", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "לרבי", "עקיבא", "נמי", "משרת", "להיתר", "מצטרף", "לאיסור", "מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "כולה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 20).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["עקיבא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["לרב", "אשי", "מדרבנן", "נשמע", "לרבי", "עקיבא"] ∧
     (words.drop 16).take 4 = ["משרת", "ליתן", "טעם", "כעיקר"] ∧
     (words.drop 29).take 4 = ["משרת", "להיתר", "מצטרף", "לאיסור"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 7 = ["מכאן", "אתה", "דן", "לכל", "איסורין", "שבתורה", "כולה"]) ∧
    (hits = [16+4, 29+4]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaProposedGeneralization
