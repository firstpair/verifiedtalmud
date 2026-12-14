import VerifiedTalmud.Catalog
/-! 66b:11–13. Index the four cases by the location of the shared eruv and the home of the resident who omitted participation. The outer court remains restricted throughout. Keeping the omission fixed, moving the deposit inward helps exactly when the omitted participant belonged to the outer court. -/
namespace Talmud.RavaNestedCourtyardMatrix
open Catalog

def paragraph11 : List String := ["רבא", "אמר", "אפילו", "שתי", "חצירות", "זו", "לפנים", "מזו", "פעמים", "מבטלין", "ופעמים", "אין", "מבטלין", "כיצד", "נתנו", "עירובן", "בחיצונה", "ושכח", "אחד", "בין", "מן", "הפנימית", "ובין", "מן", "החיצונה", "ולא", "עירב", "שתיהן", "אסורות"]
def paragraph12 : List String := ["נתנו", "עירובן", "בפנימית", "ושכח", "אחד", "מן", "הפנימית", "ולא", "עירב", "שתיהן", "אסורות"]
def paragraph13 : List String := ["שכח", "אחד", "מן", "החיצונה", "ולא", "עירב", "פנימית", "מותרת", "וחיצונה", "אסורה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
inductive Yard where
 | inner | outer
 deriving DecidableEq
def openInner (deposit missed : Yard) : Prop := deposit = .inner ∧ missed = .outer
def bothRestricted (deposit missed : Yard) : Prop := deposit = .outer ∨ missed = .inner

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (d m : Yard) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["רבא", "אמר", "אפילו", "שתי", "חצירות", "זו", "לפנים", "מזו"] ∧
     (words.drop 29).take 7 = ["נתנו", "עירובן", "בפנימית", "ושכח", "אחד", "מן", "הפנימית"] ∧
     (words.drop 40).take 4 = ["שכח", "אחד", "מן", "החיצונה"]) ∧
    (openInner d m ↔ ¬ bothRestricted d m) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> simp [openInner,bothRestricted]

theorem consequence (m : Yard) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["נתנו", "עירובן", "בחיצונה"] ∧
     (words.drop 46).take 4 = ["פנימית", "מותרת", "וחיצונה", "אסורה"]) ∧
    ((openInner .inner m ∧ ¬ openInner .outer m) ↔ m = .outer) := by
  refine ⟨by decide, ?_⟩
  simp [openInner]

end Talmud.RavaNestedCourtyardMatrix
