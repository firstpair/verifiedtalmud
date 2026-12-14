import VerifiedTalmud.Catalog
/-! 34b:8–9. Go and press bundles of reeds in the marsh, and tomorrow we will sit on them. The flags mark reeds bundled and that this was done the day before. The mishna allows only what was cut and stuck in, not what was neither. The flags mark cut and stuck in. Rav Ukva bar Abba, named as the other possible objector, has no catalog entry. -/
namespace Talmud.ReedSeatsInTheMarsh
open Catalog

def paragraph8 : List String := ["ההוא", "פולמוסא", "דאתא", "לנהרדעא", "אמר", "להו", "רב", "נחמן", "פוקו", "עבידו", "כבושי", "כבשי", "באגמא", "ולמחר", "ניזיל", "וניתיב", "עלויהו"]
def paragraph9 : List String := ["איתיביה", "רמי", "בר", "חמא", "לרב", "נחמן", "ואמרי", "לה", "רב", "עוקבא", "בר", "אבא", "לרב", "נחמן", "תלוש", "ונעוץ", "אין", "לא", "תלוש", "ולא", "נעוץ", "לא"]

def words : List String := paragraph8 ++ paragraph9
abbrev usable (detached stuckIn : Bool) := detached && stuckIn
abbrev usableByNahman (bundled beforehand : Bool) := bundled && beforehand

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 4 = ["אמר", "להו", "רב", "נחמן"]) else
  if p = «rami-b-hama» then decide ((words.drop 17).take 4 = ["איתיביה", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 8).take 5 = ["פוקו", "עבידו", "כבושי", "כבשי", "באגמא"]) ∧
    (usableByNahman b d = true ↔ (b = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 31).take 8 = ["תלוש", "ונעוץ", "אין", "לא", "תלוש", "ולא", "נעוץ", "לא"]) ∧
    (usable true true = true ∧ usable false s = false ∧ usable d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.ReedSeatsInTheMarsh
