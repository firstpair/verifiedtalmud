import VerifiedTalmud.Catalog
/-! 2a:15. The first flag records a court ruling that the fat is permitted. The second records that the eater confused forbidden fat with permitted fat and did not rely on the ruling. Rabbi Yoḥanan is modeled as exempting only one who actually relied on the ruling. -/
namespace Talmud.MistakenFatAfterRuling
open Catalog

def words : List String := ["בפלוגתא", "הורו", "ב\"ד", "שחלב", "מותר", "ונתחלף", "לו", "חלב", "בשומן", "ואכלו", "רב", "אמר", "פטור", "ור'", "יוחנן", "אמר", "חייב", "מיתיבי", "(ויקרא", "ד,", "כז)", "מעם", "הארץ", "בעשותה", "פרט", "למומר"]

abbrev ravExempt (ruled _mixup : Bool) := ruled
abbrev yohananExempt (ruled mixup : Bool) := ruled && !mixup

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 3 = ["רב", "אמר", "פטור"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["ונתחלף", "לו", "חלב", "בשומן", "ואכלו"] ∧
     (words.drop 10).take 3 = ["רב", "אמר", "פטור"]) ∧
    (ravExempt true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 2 = ["אמר", "חייב"]) ∧
    (ravExempt r m ≠ yohananExempt r m ↔ r = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.MistakenFatAfterRuling
