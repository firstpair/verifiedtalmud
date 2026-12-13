import VerifiedTalmud.Catalog
/-! 74b:6. Only the two conditional readings in the dispute over the fetus. -/
namespace Talmud.FatAndBloodInference
open Catalog

def words : List String := ["א\"ר", "שמעון", "בן", "לקיש", "לדברי", "המתיר", "בחלבו", "מתיר", "בדמו", "לדברי", "האוסר", "בחלבו", "אוסר", "בדמו", "ורבי", "יוחנן", "אמר", "אף", "לדברי", "המתיר", "בחלבו", "אוסר", "בדמו"]

def permitsBlood (p : Person) (fatAllowed : Bool) := decide (p = «rabbi-shimon-b-lakish») && fatAllowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem difference (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["לדברי", "המתיר", "בחלבו", "מתיר", "בדמו"] ∧
     (words.drop 17).take 6 = ["אף", "לדברי", "המתיר", "בחלבו", "אוסר", "בדמו"]) ∧
    (permitsBlood «rabbi-shimon-b-lakish» b ≠ permitsBlood «rabbi-yochanan-b-napacha» b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem prohibition  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 5 = ["לדברי", "האוסר", "בחלבו", "אוסר", "בדמו"]) ∧
    (permitsBlood «rabbi-shimon-b-lakish» false = false ∧ permitsBlood «rabbi-yochanan-b-napacha» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatAndBloodInference
