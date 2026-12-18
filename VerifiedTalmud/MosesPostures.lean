import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MosesPostures
open Catalog

/- SOURCE: Megillah 21a:17.
MODELING: The English paragraph numbered sixteen corresponds to Hebrew seventeen after a chapter closing. Compare Rav’s learning versus review explanation for Moses with Rava’s easy versus difficult explanation. Other proposed readings remain separate. -/

def sitting (speaker subject : Person) (review hard : Prop) :=
  subject=«moses» ∧ ((speaker=rav ∧ review) ∨ (speaker=rava ∧ hard))

def attribution17 : List String := ["כתוב", "אחד", "אומר", "(דברים", "ט,", "ט)", "ואשב", "בהר", "וכתוב", "אחד", "אומר", "(דברים", "י,", "י)", "ואנכי", "עמדתי", "בהר", "אמר", "רב", "עומד", "ולומד", "יושב", "ושונה", "ר'", "חנינא", "אמר", "לא", "עומד", "ולא", "יושב", "אלא", "שוחה", "רבי", "יוחנן", "אמר", "אין", "ישיבה", "אלא", "לשון", "עכבה", "שנאמר", "(דברים", "א,", "מו)", "ותשבו", "בקדש", "ימים", "רבים", "רבא", "אמר", "רכות", "מעומד", "וקשות", "מיושב:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution17.drop 23).take 2 = ["ר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution17.drop 32).take 2 = ["רבי", "יוחנן"]) else
  false

theorem agreement (r h : Prop) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((sitting rav «moses» r h ↔ sitting rava «moses» r h) ↔ (r ↔ h)) := by
  refine ⟨by decide, ?_⟩
  have e : rav ≠ rava := by decide
  unfold sitting
  grind

theorem conflict (r h : Prop) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((sitting rava «moses» r h ∧ ¬sitting rav «moses» r h) ↔ h ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  have e : rav ≠ rava := by decide
  unfold sitting
  grind

theorem independent :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬∃ f : Prop → Prop, ∀ r h, f (sitting rav «moses» r h) ↔ sitting rava «moses» r h) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,z⟩
  have a := z False True
  have b := z False False
  have n : rav ≠ rava := by decide
  simp [sitting,n,Ne.symm n] at a b
  contradiction

end Talmud.MosesPostures
