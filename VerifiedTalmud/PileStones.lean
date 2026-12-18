import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PileStones
open Catalog
set_option autoImplicit false

def account (p : Person) (t s b : Prop) := p=«rav-nachman-b-yaakov» ∧ ((t ∧ s) ∨ b)

def attribution6 : List String := ["א\"ל", "רבא", "לר\"נ", "מאי", "שנא", "שבר", "דהויא", "ליה", "כעין", "זביחה", "זרק", "נמי", "הויא", "ליה", "כעין", "זריקה", "א\"ל", "בעינן", "זריקה", "משתברת", "וליכא"]
def attribution7 : List String := ["אלא", "מעתה", "אבני", "בית", "מרקוליס", "במה", "יאסרו", "א\"ל", "אף", "לדידי", "קשיא", "לי", "ושאלתיה", "לרבה", "בר", "אבוה", "ורבה", "בר", "אבוה", "לחייא", "בר", "רב", "וחייא", "בר", "רב", "לרב", "וא\"ל", "נעשה", "כמגדל", "עבודת", "כוכבים"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution6.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-avuha» then decide ((attribution7.drop 13).take 3 = ["לרבה", "בר", "אבוה"]) else
  if p = «rav-hiyya-b-rav» then decide ((attribution7.drop 19).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((attribution7.drop 25).take 1 = ["לרב"]) else
  false

theorem pile (t s b : Prop) (h : account «rav-nachman-b-yaakov» t s b) (x : ¬s) : (participant «rava» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «rav» = true) ∧
    (b ∧ ¬account «rav-nachman-b-yaakov» t s False ∧ account «rav-nachman-b-yaakov» False s b) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem pair (t s u v : Prop) (x : account «rav-nachman-b-yaakov» t s False) (y : ¬account «rav-nachman-b-yaakov» u v False) (h : t ↔ u) : (participant «rava» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rav-hiyya-b-rav» = true ∧
     participant «rav» = true) ∧
    (t ∧ u ∧ s ∧ ¬v) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.PileStones
