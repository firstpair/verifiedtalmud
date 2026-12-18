import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PaschalBaseInference
open Catalog

/- SOURCE: Pesachim 64b:17–19.
MODELING: Separate Rabbi Yose HaGelili's plural reading from Rabbi Elazar's additional analogy about the side of the altar in the Passover case. Test only these implications. -/

def plural (p : Person) (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) := p=«rabbi-yose-hagelili» ∧ (firstborn ∨ tithe ∨ paschal → application ∧ parts)

def analogy (p : Person) (paschal : Prop) (application : Prop) (baseSide : Prop) := p=«rabbi-elazar-b-pedat» ∧ (paschal ∧ application → baseSide)

def attribution17 : List String := ["כהן", "הקרוב", "אצל", "המזבח", "וכו':", "מאן", "תנא", "פסח", "בזריקה", "א\"ר", "חסדא", "ר'", "יוסי", "הגלילי", "היא"]
def attribution19 : List String := ["מנלן", "דטעונין", "יסוד", "אמר", "רבי", "אלעזר", "אתיא", "זריקה", "זריקה", "מעולה", "כתיב", "הכא", "את", "דמם", "תזרוק", "על", "המזבח", "וכתיב", "התם", "(ויקרא", "א,", "יא)", "וזרקו", "בני", "אהרן", "הכהנים", "את", "דמו", "על", "המזבח", "סביב", "מה", "עולה", "טעונה", "יסוד", "אף", "פסח", "נמי", "טעון", "יסוד"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution17.drop 9).take 2 = ["א\"ר", "חסדא"]) else
  if p = «aaron» then decide ((attribution19.drop 23).take 2 = ["בני", "אהרן"]) else
  false

theorem compositeRequirement (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) (baseSide : Prop) : (participant «rav-chisda» = true ∧
     participant «aaron» = true) ∧
    (plural «rabbi-yose-hagelili» firstborn tithe paschal application parts → analogy «rabbi-elazar-b-pedat» paschal application baseSide → ¬(parts ∧ application ∧ baseSide) → ¬paschal) := by
  refine ⟨by decide, ?_⟩
  unfold plural analogy at *
  grind

theorem independentContribution (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) (baseSide : Prop) : (participant «rav-chisda» = true ∧
     participant «aaron» = true) ∧
    (plural «rabbi-yose-hagelili» firstborn tithe paschal application parts → (¬analogy «rabbi-elazar-b-pedat» paschal application baseSide ↔ paschal ∧ ¬baseSide)) := by
  refine ⟨by decide, ?_⟩
  unfold plural analogy at *
  grind

end Talmud.PaschalBaseInference
