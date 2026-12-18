import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HouseholdPortions
open Catalog
set_option autoImplicit false

def separate (p : Person) (w : Prop) (n : Nat) := p=«rabbi-yehudah-b-bava» ∧ ((w ∧ n=5) ∨ (¬w ∧ n=0))

def attribution5 : List String := ["תנו", "רבנן", "מי", "שיש", "לו", "חמש", "נשים", "מקבלות", "פרס", "מבעליהן", "וחמשה", "עבדים", "מקבלין", "פרס", "מרביהן", "רבי", "יהודה", "בן", "בתירה", "מתיר", "בנשים", "ואוסר", "בעבדים"]
def attribution7 : List String := ["אמר", "רב", "מאי", "טעמא", "דרבי", "יהודה", "בן", "בבא", "דכתיב", "(דניאל", "ב,", "מט)", "ודניאל", "בתרע", "מלכא"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution5.drop 15).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  if p = «rav» then decide ((attribution7.drop 0).take 3 = ["אמר", "רב", "מאי"]) else
  if p = «daniel» then decide ((attribution7.drop 12).take 1 = ["ודניאל"]) else
  false

theorem total (w : Prop) (a b : Nat) (x : separate «rabbi-yehudah-b-bava» w a) (y : separate «rabbi-yehudah-b-bava» (¬w) b) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav» = true ∧
     participant «daniel» = true) ∧
    (a+b=5 ∧ (b<a ↔ w)) := by
  refine ⟨by decide, ?_⟩
  unfold separate at *
  grind

theorem coverage (w : Prop) (a b k : Nat) (x : separate «rabbi-yehudah-b-bava» w a) (y : separate «rabbi-yehudah-b-bava» (¬w) b) (h : k≤5) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav» = true ∧
     participant «daniel» = true) ∧
    ((a≤k ∧ b≤5-k) ↔ k=a) := by
  refine ⟨by decide, ?_⟩
  unfold separate at *
  grind

end Talmud.HouseholdPortions
