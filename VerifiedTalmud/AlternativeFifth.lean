import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AlternativeFifth
open Catalog
set_option autoImplicit false

def five (p : Person) (r c : Nat) := p=«abaye» ∧ 3+r+c=5 ∧ r=1 ∧ c≤1

def attribution7 : List String := ["איתמר", "המעלה", "אברי", "בעלי", "מומין", "לגבי", "מזבח", "אמר", "רבא", "עובר", "משום", "בל", "תקטירו", "כולו", "ומשום", "בל", "תקטירו", "מקצתו", "(אמר", "אביי)", "אין", "לוקין", "על", "לאו", "שבכללות"]
def attribution10 : List String := ["אמר", "אביי", "אפיק", "הקטרת", "מקצתו", "ועייל", "קבלת", "הדם", "קבלת", "דם", "לר'", "יוסי", "ברבי", "יהודה", "אית", "ליה", "לתנא", "קמא", "לית", "ליה", "קשיא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution7.drop 7).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((attribution10.drop 10).take 4 = ["לר'", "יוסי", "ברבי", "יהודה"]) else
  false

theorem need (r c : Nat) (h : five «abaye» r c) : (participant «rava» = true ∧
     participant «rabbi-yose-b-yehudah» = true) ∧
    (c=1 ∧ ¬five «abaye» r 0) := by
  refine ⟨by decide, ?_⟩
  unfold five at *
  grind

theorem replace (r : Nat) : (participant «rava» = true ∧
     participant «rabbi-yose-b-yehudah» = true) ∧
    (five «abaye» r 1 ↔ 3+r=4) := by
  refine ⟨by decide, ?_⟩
  unfold five at *
  grind

end Talmud.AlternativeFifth
