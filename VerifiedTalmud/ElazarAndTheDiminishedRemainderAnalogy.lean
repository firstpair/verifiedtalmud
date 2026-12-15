import VerifiedTalmud.Catalog
/-! 8a:7. Consider only a loss between removal and burning of the handful. Assume no independent impediment. The reply assigns Elazar the permissive side of the dispute over loss of the remainder. -/
namespace Talmud.ElazarAndTheDiminishedRemainderAnalogy
open Catalog

def words : List String := ["אלא", "מעתה", "תיהוי", "כשירים", "שחסרו", "בין", "קמיצה", "להקטרה", "דאין", "מקטירין", "קומץ", "עליהן", "לאו", "פלוגתא", "נינהו", "רבי", "אלעזר", "סבר", "לה", "כמ\"ד", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "מקטיר", "קומץ", "עליהן"]

abbrev teacher := «rabbi-elazar-b-pedat»
abbrev burn (lenient diminished : Bool) := !diminished || lenient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 9 = ["כשירים", "שחסרו", "בין", "קמיצה", "להקטרה", "דאין", "מקטירין", "קומץ", "עליהן"]) ∧
    (burn false d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 13 = ["רבי", "אלעזר", "סבר", "לה", "כמ\"ד", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "מקטיר", "קומץ", "עליהן"]) ∧
    (teacher = «rabbi-elazar-b-pedat» ∧ (burn true d ≠ burn false d ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ElazarAndTheDiminishedRemainderAnalogy
