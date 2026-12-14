import VerifiedTalmud.Catalog
/-! 14b:1–3. A bath is three cubic cubits and holds forty se’a. Three hundred cubic cubits give one hundred baths and one hundred and fifty give fifty, so four hundred and fifty suffice. The Gemara then answers that the sea Solomon made was round. -/
namespace Talmud.SolomonsSeaInRitualBaths
open Catalog

def paragraph1 : List String := ["במים", "במי", "מקוה", "כל", "בשרו", "מים", "שכל", "גופו", "עולה", "בהן", "וכמה", "הן", "אמה", "על", "אמה", "ברום", "שלש", "אמות", "ושיערו", "חכמים", "מי", "מקוה", "ארבעים", "סאה"]
def paragraph2 : List String := ["כמה", "הוו", "להו", "חמש", "מאה", "גרמידי", "לתלת", "מאה", "מאה", "למאה", "וחמשין", "חמשין", "בארבע", "מאה", "וחמשין", "סגיא"]
def paragraph3 : List String := ["הני", "מילי", "בריבועא", "ים", "שעשה", "שלמה", "עגול", "היה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 44).take 2 = ["שעשה", "שלמה"]) else
  false

theorem textualCase (cubits seah : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 18).take 6 = ["ושיערו", "חכמים", "מי", "מקוה", "ארבעים", "סאה"]) ∧
    (cubits = 3 → seah = 40 → 150 * cubits = 450 ∧ 150 * seah = 6000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total a b : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 27).take 3 = ["חמש", "מאה", "גרמידי"]) ∧
    (total = 500 → a = 300 → b = 150 → a + b = 450 ∧ a + b ≤ total ∧ a / 3 + b / 3 = 150) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SolomonsSeaInRitualBaths
