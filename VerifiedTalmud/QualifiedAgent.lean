import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.QualifiedAgent
open Catalog
set_option autoImplicit false

def necessary (p : Person) (q a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a → q)

def attribution1 : List String := ["מכלל", "דעבד", "כשר", "אמר", "רב", "אסי", "אמר", "רבי", "יוחנן", "אין", "העבד", "נעשה", "שליח", "לקבל", "גט", "לאשה", "מיד", "בעלה", "לפי", "שאינו", "בתורת", "גיטין", "וקדושין"]
def attribution2 : List String := ["מתקיף", "לה", "ר'", "אלעזר", "טעמא", "במילתא", "דליתיה", "הא", "במילתא", "דאיתיה", "כשר"]

def participant (p : Person) : Bool :=
  if p = «rav-asi-gittin-23b» then decide ((attribution1.drop 4).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution2.drop 2).take 2 = ["ר'", "אלעזר"]) else
  false

theorem converse (q a : Prop) : (participant «rav-asi-gittin-23b» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (necessary «rabbi-yochanan-b-napacha» q a ∧ ¬(q → a) ↔ q ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold necessary at *
  grind

theorem limit (q : Prop) : (participant «rav-asi-gittin-23b» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (necessary «rabbi-yochanan-b-napacha» q True ∧ necessary «rabbi-yochanan-b-napacha» q False ↔ q) := by
  refine ⟨by decide, ?_⟩
  unfold necessary at *
  grind

end Talmud.QualifiedAgent
