import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LibationRecovery
open Catalog
set_option autoImplicit false

def possible (a c m : Prop) := ((m → a) ∧ (c → ¬m))

def attribution2 : List String := ["כמאן", "אזלא", "הא", "(דתניא)", "נסכים", "בתחילה", "מועלין", "בהן", "ירדו", "לשיתין", "אין", "מועלין", "בהן", "לימא", "רבי", "אלעזר", "בר", "צדוק", "היא", "דאי", "רבנן", "הא", "נחתו", "להו", "לתהום"]
def attribution4 : List String := ["ואיכא", "דאמרי", "לימא", "רבנן", "היא", "ולא", "ר'", "אלעזר", "בר", "צדוק", "דאי", "רבי", "אלעזר", "אכתי", "בקדושתייהו", "קיימי", "אפילו", "תימא", "רבי", "אלעזר", "אין", "לך", "דבר", "שנעשה", "מצותו", "ומועלין", "בו", "אמר", "ריש", "לקיש", "בזמן", "שמנסכין", "יין", "על", "גבי", "מזבח", "פוקקין", "את", "השיתין", "לקיים", "מה", "שנאמר", "בקדש", "הסך", "נסך", "שכר", "לה'"]

def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((attribution2.drop 14).take 4 = ["רבי", "אלעזר", "בר", "צדוק"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution4.drop 28).take 2 = ["ריש", "לקיש"]) else
  false

theorem available (a c : Prop) : (participant «elazar-ben-tzadok-unspecified» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (possible a c True ↔ a ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

theorem survives (c : Prop) : (participant «elazar-ben-tzadok-unspecified» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((possible True c True ↔ ¬c) ∧ possible True c False ∧ ¬ possible False c True) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

end Talmud.LibationRecovery
