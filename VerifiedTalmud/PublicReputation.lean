import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PublicReputation
open Catalog
set_option autoImplicit false

def reading (p : Person) (i o c k : Prop) := p=«rava» ∧ ((i → o) ∧ (c → k))

def attribution8 : List String := ["והא", "כתיב", "(ישעיהו", "מח,", "טז)", "לא", "מראש", "בסתר", "דברתי", "ההוא", "ביומי", "דכלה"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution8.drop 2).take 3 = ["(ישעיהו", "מח,", "טז)"]) else
  false

theorem counter (k : Prop) : (participant «isaiah» = true) ∧
    (reading «rava» True True False k ∧ ¬reading «rava» True False False k) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem ordinary (i o c k : Prop) (h : reading «rava» i o c k) (l : i) (m : ¬k) : (participant «isaiah» = true) ∧
    (o ∧ ¬c ∧ ¬(o → c)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.PublicReputation
