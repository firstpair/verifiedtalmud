import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RememberedYears
open Catalog
set_option autoImplicit false

def milestones (p : Person) (b j r d : Nat) := p=«rava» ∧ (r=b+70 ∧ d=j+70)

def attribution3 : List String := ["מ\"מ", "קשו", "קראי", "אהדדי", "כתיב", "(ירמיהו", "כט,", "י)", "מלאות", "לבבל", "וכתיב", "(דניאל", "ט,", "ב)", "לחרבות", "ירושלם"]
def attribution4 : List String := ["אמר", "רבא", "לפקידה", "בעלמא", "והיינו", "דכתיב", "(עזרא", "א,", "ב)", "כה", "אמר", "כורש", "מלך", "פרס", "כל", "ממלכות", "הארץ", "נתן", "לי", "ה'", "אלהי", "השמים", "והוא", "פקד", "עלי", "לבנות", "לו", "בית", "בירושלם"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution3.drop 5).take 1 = ["(ירמיהו"]) else
  if p = «daniel» then decide ((attribution3.drop 11).take 1 = ["(דניאל"]) else
  if p = «ezra» then decide ((attribution4.drop 6).take 1 = ["(עזרא"]) else
  if p = «cyrus» then decide ((attribution4.drop 11).take 1 = ["כורש"]) else
  false

theorem separate (b j r d : Nat) (x : milestones «rava» b j r d) (y : b<j) : (participant «jeremiah» = true ∧
     participant «daniel» = true ∧
     participant «ezra» = true ∧
     participant «cyrus» = true) ∧
    (r<d ∧ d-r=j-b) := by
  refine ⟨by decide, ?_⟩
  unfold milestones at *
  grind

theorem conflict (b j r d : Nat) (x : milestones «rava» b j r d) : (participant «jeremiah» = true ∧
     participant «daniel» = true ∧
     participant «ezra» = true ∧
     participant «cyrus» = true) ∧
    (r=d ↔ b=j) := by
  refine ⟨by decide, ?_⟩
  unfold milestones at *
  grind

end Talmud.RememberedYears
