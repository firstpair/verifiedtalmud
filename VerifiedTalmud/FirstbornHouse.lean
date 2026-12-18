import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstbornHouse
open Catalog
set_option autoImplicit false

def substitute (p : Person) (o h : Prop) := p=«rabbi-akiva» ∧ (h → o)

def attribution12 : List String := ["מתני׳", "הכהנים", "ממירין", "בשלהן", "וישראל", "ממירין", "בשלהן", "אין", "הכהנים", "ממירין", "לא", "בחטאת", "ולא", "באשם", "ולא", "בבכור", "אמר", "רבי", "יוחנן", "בן", "נורי", "מפני", "מה", "אין", "ממירין", "בבכור", "אמר", "לו", "ר'", "עקיבא", "חטאת", "ואשם", "מתנה", "לכהן", "ובכור", "מתנה", "לכהן", "מה", "חטאת", "ואשם", "אין", "ממירין", "בו", "אף", "בכור", "אין", "ממירין", "בו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((attribution12.drop 16).take 6 = ["אמר", "רבי", "יוחנן", "בן", "נורי", "מפני"]) else
  false

theorem recipient (o h : Prop) (v : substitute «rabbi-akiva» o h) (x : ¬o) : (participant «rabbi-yohanan-b-nuri» = true) ∧
    (¬h ∧ ¬substitute «rabbi-akiva» o True) := by
  refine ⟨by decide, ?_⟩
  unfold substitute at *
  grind

theorem distinguish (o h : Prop) (v : substitute «rabbi-akiva» o h) (x : ¬o) (l : Prop) (a : l) : (participant «rabbi-yohanan-b-nuri» = true) ∧
    (¬(l → h) ∧ ¬(l → o)) := by
  refine ⟨by decide, ?_⟩
  unfold substitute at *
  grind

end Talmud.FirstbornHouse
