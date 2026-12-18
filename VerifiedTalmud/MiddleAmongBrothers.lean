import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MiddleAmongBrothers
open Catalog

/- SOURCE: Sotah 42b:5.
MODELING: Test Shmuel's middle reading of the epithet as an exact middle in an ordered sibling group including the subject. Do not assume an actual group size or a particular ordering criterion. -/

def middle (p : Person) (earlier : Nat) (later : Nat) (total : Nat) := p=«shmuel-(amora)» ∧ earlier=later ∧ total=earlier+1+later

def attribution5 : List String := ["(שמואל", "א", "יז,", "ד)", "ויצא", "איש", "הבינים", "ממחנות", "פלשתים", "וגו'", "מאי", "בינים", "אמר", "רב", "שמבונה", "מכל", "מום", "ושמואל", "אמר", "בינוני", "שבאחיו", "דבי", "רבי", "שילא", "אמר", "שהוא", "עשוי", "כבנין", "רבי", "יוחנן", "אמר", "בר", "מאה", "פפי", "וחדא", "נאנאי"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution5.drop 12).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-sheila» then decide ((attribution5.drop 22).take 2 = ["רבי", "שילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 28).take 2 = ["רבי", "יוחנן"]) else
  if p = «goliath» then decide ((attribution5.drop 5).take 2 = ["איש", "הבינים"]) else
  false

theorem oddTotal (earlier : Nat) (later : Nat) (total : Nat) : (participant «rav» = true ∧
     participant «rabbi-sheila» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «goliath» = true) ∧
    (middle «shmuel-(amora)» earlier later total → total=2*earlier+1 ∧ total=2*later+1) := by
  refine ⟨by decide, ?_⟩
  unfold middle at *
  grind

theorem additionalMembers (earlier : Nat) (later total a b : Nat) : (participant «rav» = true ∧
     participant «rabbi-sheila» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «goliath» = true) ∧
    (middle «shmuel-(amora)» earlier later total → (middle «shmuel-(amora)» (earlier+a) (later+b) (total+a+b) ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  unfold middle at *
  grind

end Talmud.MiddleAmongBrothers
