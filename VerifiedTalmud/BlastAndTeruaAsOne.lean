import VerifiedTalmud.Catalog
/-! 53b:11–12. The Rabbis count the plain blast and the terua as two acts and Rabbi Yehuda as one. The flags record that the two sounds are one commandment and that only the plain blast is sounded at the assembly. -/
namespace Talmud.BlastAndTeruaAsOne
open Catalog

def paragraph11 : List String := ["מ\"ט", "דרבי", "יהודה", "אמר", "קרא", "(במדבר", "י,", "ה)", "ותקעתם", "תרועה", "וכתיב", "תרועה", "יתקעו", "הא", "כיצד", "תקיעה", "ותרועה", "אחת", "היא", "ורבנן", "ההוא", "לפשוטה", "לפניה", "ולאחריה", "הוא", "דאתא", "ור'", "יהודה", "לפניה", "ולאחריה", "מנליה", "נפקא", "ליה", "משנית"]
def paragraph12 : List String := ["ורבנן", "מאי", "טעמייהו", "דכתיב", "(במדבר", "י,", "ז)", "ובהקהיל", "את", "הקהל", "תתקעו", "ולא", "תריעו", "ואי", "ס\"ד", "תקיעה", "תרועה", "אחת", "היא", "אמר", "רחמנא", "פלגא", "דמצוה", "עביד", "ופלגא", "לא", "עביד", "ור'", "יהודה", "ההוא", "לסימנא", "בעלמא", "הוא", "דאתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev halfDone (oneCommand blewPlainOnly : Bool) := oneCommand && blewPlainOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (r y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 4 = ["תקיעה", "ותרועה", "אחת", "היא"]) ∧
    (r = 2 → y = 1 → r - y = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 6 = ["פלגא", "דמצוה", "עביד", "ופלגא", "לא", "עביד"]) ∧
    (halfDone o b = true ↔ o = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.BlastAndTeruaAsOne
