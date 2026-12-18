import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MistakenEating
open Catalog
set_option autoImplicit false

def culpability (p : Person) (m d : Prop) := p=«rabbi-akiva» ∧ (m → d)

def attribution7 : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(ויקרא", "ה,", "יז)", "ולא", "ידע", "ואשם", "ונשא", "עונו", "כשהיה", "רבי", "עקיבא", "מגיע", "לפסוק", "זה", "היה", "בוכה", "ומה", "מי", "שנתכוין", "לאכול", "שומן", "ועלה", "בידו", "חלב", "אמרה", "תורה", "ולא", "ידע", "ואשם", "ונשא", "עונו", "מי", "שנתכוין", "לאכול", "חלב", "ועלה", "בידו", "חלב", "על", "אחת", "כמה", "וכמה", "איסי", "בן", "יהודה", "אומר", "ולא", "ידע", "ואשם", "ונשא", "עונו", "על", "דבר", "זה", "ידוו", "כל", "הדווים"]

def participant (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((attribution7.drop 46).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem argument (m d : Prop) (x : culpability «rabbi-akiva» m d) (h : m) : (participant «issi-b-yehudah» = true) ∧
    (d ∧ ¬culpability «rabbi-akiva» m False) := by
  refine ⟨by decide, ?_⟩
  unfold culpability at *
  grind

theorem asymmetry (m : Prop) : (participant «issi-b-yehudah» = true) ∧
    ((culpability «rabbi-akiva» m True ∧ culpability «rabbi-akiva» m False) ↔ ¬m) := by
  refine ⟨by decide, ?_⟩
  unfold culpability at *
  grind

end Talmud.MistakenEating
