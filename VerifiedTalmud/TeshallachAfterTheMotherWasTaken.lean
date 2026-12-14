import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 141a:8–9. The flags describe what stands against the other positive mitzva: a prohibition and a positive mitzva to send the mother away. A positive mitzva does not override both together. Once he took the mother, the prohibition is spent and only the positive mitzva remains, so one might think another positive mitzva overrides it; teshallaḥ teaches otherwise. The Rav Kahana addressed is not identified among his namesakes. -/
namespace Talmud.TeshallachAfterTheMotherWasTaken
open Catalog

def paragraph8 : List String := ["א\"ל", "ר'", "אבא", "בריה", "דרב", "יוסף", "בר", "רבא", "לרב", "כהנא", "אלא", "טעמא", "דכתב", "רחמנא", "תשלח", "הא", "לאו", "הכי", "הוה", "אמינא", "לדבר", "מצוה", "לא", "עשה", "ולא", "תעשה", "הוא", "ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה"]
def paragraph9 : List String := ["לא", "צריכא", "דעבר", "ושקלה", "לאם", "דלאו", "עבריה", "עשה", "הוא", "דאיכא", "ליתי", "עשה", "ולידחי", "עשה", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9
abbrev overridesSending (prohibitionRemains positiveRemains : Bool) := !(prohibitionRemains && positiveRemains)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-rav-yosef-b-rava» then decide ((words.drop 2).take 6 = ["אבא", "בריה", "דרב", "יוסף", "בר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba-b-rav-yosef-b-rava» = true ∧
     (words.drop 27).take 6 = ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה"]) ∧
    (overridesSending true true = false ∧ overridesSending true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba-b-rav-yosef-b-rava» = true ∧
     (words.drop 33).take 5 = ["לא", "צריכא", "דעבר", "ושקלה", "לאם"]) ∧
    (overridesSending false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeshallachAfterTheMotherWasTaken
