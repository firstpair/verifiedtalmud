import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NapkinDistinction
open Catalog

/- SOURCE: Chullin 107b:2–3.
MODELING: Model Shmuel’s teaching as two categories. PureFood denotes the separate non-teruma purity category. The teaching is silent on outsiders. -/

def categories (p : Person) (teruma : Prop) (pureFood : Prop) (permitted : Prop) := p=«shmuel-(amora)» ∧ (teruma → permitted) ∧ (pureFood → ¬permitted)

def attribution2 : List String := ["כי", "סליק", "ר'", "זירא", "אשכחינהו", "לר'", "אמי", "ור'", "אסי", "דקאכלי", "בבלאי", "חמתות", "אמר", "תרי", "גברי", "רברבי", "כוותייכו", "ליטעו", "בדרב", "ושמואל", "הא", "דעתי", "קצרה", "קאמר"]
def attribution3 : List String := ["אשתמיטתיה", "הא", "דאמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל", "התירו", "מפה", "לאוכלי", "תרומה", "ולא", "התירו", "מפה", "לאוכלי", "טהרות", "ורבי", "אמי", "ורבי", "אסי", "כהנים", "הוו"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution2.drop 2).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-ammi» then decide ((attribution2.drop 5).take 2 = ["לר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((attribution2.drop 7).take 2 = ["ור'", "אסי"]) else
  if p = «rav» then decide ((attribution2.drop 18).take 1 = ["בדרב"]) else
  if p = «rav-tahlifa-bar-avimi» then decide ((attribution3.drop 3).take 4 = ["רב", "תחליפא", "בר", "אבימי"]) else
  false

theorem categoriesSeparate (teruma : Prop) (pureFood : Prop) (permitted : Prop) : (participant «rav-zera» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav» = true ∧
     participant «rav-tahlifa-bar-avimi» = true) ∧
    (categories «shmuel-(amora)» teruma pureFood permitted → ¬(teruma ∧ pureFood)) := by
  refine ⟨by decide, ?_⟩
  unfold categories at *
  grind

theorem classFromDecision (teruma : Prop) (pureFood : Prop) (permitted : Prop) : (participant «rav-zera» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav» = true ∧
     participant «rav-tahlifa-bar-avimi» = true) ∧
    (categories «shmuel-(amora)» teruma pureFood permitted → teruma ∨ pureFood → (permitted ↔ teruma) ∧ (¬permitted ↔ pureFood)) := by
  refine ⟨by decide, ?_⟩
  unfold categories at *
  grind

end Talmud.NapkinDistinction
