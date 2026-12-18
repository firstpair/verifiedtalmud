import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExileWitness
open Catalog
set_option autoImplicit false

/- Distinguish literal childlessness from absence of royal succession. -/
def laterChild (reader son : Person) (children kings : Nat) :=
  reader = «rabbi-yochanan-b-napacha» ∧ son = «shaltiel» ∧
  0 < children ∧ kings ≤ children

def attribution14 : List String := ["ר'", "יוחנן", "אמר", "גלות", "מכפרת", "על", "הכל", "שנאמר", "(ירמיהו", "כב,", "ל)", "(כה", "אמר", "ה')", "כתבו", "את", "האיש", "הזה", "ערירי", "גבר", "לא", "יצלח", "בימיו", "כי", "לא", "יצלח", "מזרעו", "איש", "יושב", "על", "כסא", "דוד", "ומושל", "עוד", "ביהודה", "ובתר", "דגלה", "כתיב", "(דברי", "הימים", "א", "ג,", "יז)", "ובני", "יכניה", "אסיר", "(בנו)", "שלתיאל", "בנו", "אסיר", "שעיברתו", "אמו", "בבית", "האסורין", "שלתיאל", "ששתלו", "אל", "שלא", "כדרך", "הנשתלין", "גמירי", "שאין", "האשה", "מתעברת", "מעומד"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution14.drop 8).take 3 = ["(ירמיהו", "כב,", "ל)"]) else
  if p = «jehoiachin» then decide ((attribution14.drop 44).take 1 = ["יכניה"]) else
  if p = «king-david» then decide ((attribution14.drop 30).take 2 = ["כסא", "דוד"]) else
  false

theorem two_claims (n k : Nat)
    (h : laterChild «rabbi-yochanan-b-napacha» «shaltiel» n k) :
    (participant «jeremiah» = true ∧
     participant «jehoiachin» = true ∧
     participant «king-david» = true) ∧
    (n ≠ 0 ∧ (k = 0 → k < n)) := by
  refine ⟨by decide, ?_⟩
  unfold laterChild at h
  omega

theorem succession_underdetermined (n : Nat) (h : 0 < n) :
    (participant «jeremiah» = true ∧
     participant «jehoiachin» = true ∧
     participant «king-david» = true) ∧
    (∃ x y, laterChild «rabbi-yochanan-b-napacha» «shaltiel» n x ∧
      laterChild «rabbi-yochanan-b-napacha» «shaltiel» n y ∧ x=0 ∧ 0<y) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0,1,by simp [laterChild,h]; omega⟩

end Talmud.ExileWitness
