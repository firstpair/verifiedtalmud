import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SashObjections
open Catalog

/- SOURCE: Zevachim 19a:3–5.
MODELING: Consider the small sash in the Temple without the separate blood-extraction issue. Track extra clothing under Rabbi Yohanan and the distinct interposition objection as posed, with the two stated escapes. Freedom from both objections is only local. -/

def extra (p : Person) (clothesSite : Prop) := p=«rabbi-yochanan-b-napacha» ∧ clothesSite

def interposes (rightHand : Prop) (serviceSite : Prop) := rightHand ∧ serviceSite

def attribution4 : List String := ["אמר", "ר'", "יהודה", "בריה", "דרבי", "חייא", "לא", "שנו", "אלא", "גמי", "אבל", "צילצול", "קטן", "הוי", "יתור", "בגדים", "ורבי", "יוחנן", "אמר", "לא", "אמרו", "יתור", "בגדים", "אלא", "במקום", "בגדים", "אבל", "שלא", "במקום", "בגדים", "לא", "הוי", "יתור"]

def participant (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((attribution4.drop 0).take 6 = ["אמר", "ר'", "יהודה", "בריה", "דרבי", "חייא"]) else
  false

theorem separateObjections (clothesSite : Prop) (rightHand : Prop) (serviceSite : Prop) : (participant «yehudah-b-hiyya» = true) ∧
    (¬extra «rabbi-yochanan-b-napacha» clothesSite ∧ ¬interposes rightHand serviceSite ↔ ¬clothesSite ∧ (¬rightHand ∨ ¬serviceSite)) := by
  refine ⟨by decide, ?_⟩
  unfold extra interposes at *
  grind

theorem whenSwitchingHandsHelps (clothesSite : Prop) (serviceSite : Prop) : (participant «yehudah-b-hiyya» = true) ∧
    ((extra «rabbi-yochanan-b-napacha» clothesSite ∨ interposes True serviceSite) ∧ ¬(extra «rabbi-yochanan-b-napacha» clothesSite ∨ interposes False serviceSite) ↔ ¬clothesSite ∧ serviceSite) := by
  refine ⟨by decide, ?_⟩
  unfold extra interposes at *
  grind

end Talmud.SashObjections
