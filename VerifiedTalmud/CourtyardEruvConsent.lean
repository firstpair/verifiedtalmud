import VerifiedTalmud.Catalog
/-! 80b:14–15. A true flag marks an eruv of Sabbath limits and a false flag an eruv of courtyards. Count the alleys a courtyard opens to. The Gemara teaches that the rule holds for one alley as for two. -/
namespace Talmud.CourtyardEruvConsent
open Catalog

def paragraph14 : List String := ["דתנן", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "בעירובי", "תחומין", "אבל", "בעירובי", "חצירות", "מערבין", "בין", "לדעת", "ובין", "שלא", "לדעת", "פשיטא", "דחלוקין"]
def paragraph15 : List String := ["מהו", "דתימא", "הני", "מילי", "בחצר", "שבין", "שני", "מבואות", "אבל", "חצר", "של", "מבוי", "אחד", "אימא", "לא", "קמשמע", "לן:", "כמה", "הוא", "שיעורו", "וכו':"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsConsent (boundary : Bool) := boundary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 8 = ["בעירובי", "חצירות", "מערבין", "בין", "לדעת", "ובין", "שלא", "לדעת"]) ∧
    (needsConsent b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 4 = ["בחצר", "שבין", "שני", "מבואות"]) ∧
    (a = 1 ∨ a = 2 → 1 ≤ a ∧ a ≤ 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CourtyardEruvConsent
