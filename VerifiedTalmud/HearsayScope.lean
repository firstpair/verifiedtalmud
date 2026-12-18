import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HearsayScope
open Catalog

/- SOURCE: Shabbat 145b:2–3.
MODELING: Contrast Ami's restricted reading with Asi's broader eligibility condition. Marriage marks testimony permitting remarriage, eligible a subject on which a woman may testify. Use the second Asi catalog entry because the text pairs him with Ami. Treat both clauses as necessary conditions. -/

def narrow (p : Person) (marriage : Prop) (accepted : Prop) := p=«rabbi-ammi» ∧ (accepted → marriage)

def wide (p : Person) (eligible : Prop) (accepted : Prop) := p=«rabbi-assi» ∧ (accepted → eligible)

def attribution3 : List String := ["א\"ל", "רב", "אמי", "לרב", "אסי", "והא", "תנא", "דבי", "מנשיא", "אין", "עד", "מפי", "עד", "כשר", "אלא", "לעדות", "אשה", "בלבד", "אימא", "לעדות", "שהאשה", "כשרה", "לה", "בלבד", "רב", "יימר", "אכשר", "עד", "מפי", "עד", "לבכור", "קרי", "עליה", "מרימר", "יימר", "שרי", "בוכרא", "והלכתא", "עד", "מפי", "עד", "כשר", "לבכור:"]

def participant (p : Person) : Bool :=
  if p = «school-of-menashiya-shabbat» then decide ((attribution3.drop 7).take 2 = ["דבי", "מנשיא"]) else
  if p = «rav-yeimar» then decide ((attribution3.drop 24).take 2 = ["רב", "יימר"]) else
  if p = «mareimar» then decide ((attribution3.drop 33).take 1 = ["מרימר"]) else
  false

theorem firstbornCase (marriage : Prop) (eligible : Prop) (accepted : Prop) : (participant «school-of-menashiya-shabbat» = true ∧
     participant «rav-yeimar» = true ∧
     participant «mareimar» = true) ∧
    (accepted → ¬marriage → ¬narrow «rabbi-ammi» marriage accepted ∧ (wide «rabbi-assi» eligible accepted ↔ eligible)) := by
  refine ⟨by decide, ?_⟩
  unfold narrow wide at *
  grind

theorem noConverseTransfer (marriage : Prop) (eligible : Prop) (accepted : Prop) : (participant «school-of-menashiya-shabbat» = true ∧
     participant «rav-yeimar» = true ∧
     participant «mareimar» = true) ∧
    ((marriage → eligible) → narrow «rabbi-ammi» marriage accepted → wide «rabbi-assi» eligible accepted ∧ wide «rabbi-assi» True True ∧ ¬narrow «rabbi-ammi» False True) := by
  refine ⟨by decide, ?_⟩
  unfold narrow wide at *
  grind

end Talmud.HearsayScope
