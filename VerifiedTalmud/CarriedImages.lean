import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CarriedImages
open Catalog
set_option autoImplicit false

def reports (p : Person) (b s u : Prop) := p=«king-david» ∧ (b ∧ s ∧ (u → ¬(b ∧ s)))

def attribution9 : List String := ["אמר", "להם", "והלא", "כבר", "נאמר", "(שמואל", "ב", "ה,", "כא)", "ויעזבו", "שם", "את", "עצביהם", "וישאם", "דוד", "ואנשיו", "ומאי", "משמע", "דהאי", "וישאם", "דוד", "לישנא", "דזרויי", "הוא", "כדמתרגם", "רב", "יוסף", "(ישעיהו", "מא,", "טז)", "תזרם", "ורוח", "תשאם", "ומתרגמינן", "תזרינון", "ורוח", "תטלטלינון"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution9.drop 25).take 2 = ["רב", "יוסף"]) else
  if p = «isaiah» then decide ((attribution9.drop 27).take 1 = ["(ישעיהו"]) else
  false

theorem inconsistent (b s : Prop) (x : reports «king-david» b s True) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «isaiah» = true) ∧
    (False) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

theorem condition (u : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «isaiah» = true) ∧
    (reports «king-david» True True u ↔ ¬u) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

end Talmud.CarriedImages
