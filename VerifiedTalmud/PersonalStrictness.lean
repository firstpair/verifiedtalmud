import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PersonalStrictness
open Catalog
set_option autoImplicit false

def practice (p : Person) (a d c : Prop) := p=«rabbi-meir» ∧ (a ∧ (d → c) ∧ ¬c)

def attribution3 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מאי", "שנא", "כמון", "בי\"ט", "דחזי", "לקדרה", "יין", "ושמן", "חזי", "נמי", "בשבת", "לחולה", "דתניא", "אין", "טורפין", "יין", "ושמן", "לחולה", "בשבת", "אמר", "ר\"ש", "בן", "אלעזר", "משום", "ר\"מ", "אף", "טורפין", "יין", "ושמן"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution3.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution3.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution3.drop 23).take 4 = ["אמר", "ר\"ש", "בן", "אלעזר"]) else
  false

theorem refusal (a d c : Prop) (x : practice «rabbi-meir» a d c) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (¬d ∧ ¬(a → d)) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

theorem infer (a d c : Prop) (x : practice «rabbi-meir» a d c) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (¬(¬d → ¬a) ∧ ¬practice «rabbi-meir» a a c) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

end Talmud.PersonalStrictness
