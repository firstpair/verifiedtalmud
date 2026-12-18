import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RegularCheck
open Catalog
set_option autoImplicit false

def check (p : Person) (r a : Prop) := p=«shmuel-(amora)» ∧ ¬r ∨ a

def attribution8 : List String := ["גופא", "אמר", "רבי", "זירא", "אמר", "רבי", "אבא", "בר", "ירמיה", "אמר", "שמואל", "אשה", "שאין", "לה", "וסת", "אסורה", "לשמש", "עד", "שתבדוק", "אמר", "ליה", "ר'", "זירא", "לרבי", "אבא", "בר", "ירמיה", "אין", "לה", "וסת", "בעיא", "בדיקה", "יש", "לה", "וסת", "לא", "בעיא", "בדיקה"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution8.drop 2).take 2 = ["רבי", "זירא"]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((attribution8.drop 5).take 4 = ["רבי", "אבא", "בר", "ירמיה"]) else
  false

theorem difference (r : Prop) : (participant «rav-zera» = true ∧
     participant «rebbi-abba-b-jeremiah» = true) ∧
    (check «shmuel-(amora)» r True ∧ ¬check «shmuel-(amora)» r False ↔ r) := by
  refine ⟨by decide, ?_⟩
  unfold check at *
  grind

theorem contrast (a : Prop) : (participant «rav-zera» = true ∧
     participant «rebbi-abba-b-jeremiah» = true) ∧
    (check «shmuel-(amora)» False a ∧ ¬check «shmuel-(amora)» True a ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold check at *
  grind

end Talmud.RegularCheck
