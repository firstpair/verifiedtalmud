import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MiracleSites
open Catalog
set_option autoImplicit false

def bless (p : Person) (c i : Prop) := p=«rava» ∧ (c ∨ i)

def attribution10 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רבי", "יוחנן", "דאמר", "קרא", "(שמות", "יח,", "י)", "ויאמר", "יתרו", "ברוך", "ה'", "אשר", "הציל", "וגו'"]
def attribution12 : List String := ["מר", "בריה", "דרבינא", "הוה", "קאזיל", "בפקתא", "דערבות", "וצחא", "למיא", "איתעביד", "ליה", "ניסא", "איברי", "ליה", "עינא", "דמיא", "ואישתי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «yitro» then decide ((attribution10.drop 13).take 1 = ["יתרו"]) else
  if p = «mar-b-ravina» then decide ((attribution12.drop 0).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem personal (c : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «yitro» = true ∧
     participant «mar-b-ravina» = true) ∧
    (bless «rava» c True ∧ ¬bless «rava» c False ↔ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold bless at *
  grind

theorem universal (c : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «yitro» = true ∧
     participant «mar-b-ravina» = true) ∧
    ((∀ i, bless «rava» c i) ↔ c) := by
  refine ⟨by decide, ?_⟩
  unfold bless
  constructor
  · intro h
    specialize h False
    grind
  · grind

end Talmud.MiracleSites
