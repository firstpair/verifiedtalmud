import VerifiedTalmud.Catalog
/-! 85b:18. Count days from today. With no terminal bound, the first released day cannot be followed by a return under this clause. In the case Rava puts to Rav Naḥman, today is the only day of release. The expression forever excludes this schedule without deciding a separate law for time-limited formulas. -/
namespace Talmud.NoRestorationTomorrow
open Catalog

def words : List String := ["ולעלם"]
def context86ap1 : List String := ["לאפוקי", "מדבעא", "מיניה", "רבא", "מרב", "נחמן", "דאמר", "היום", "אי", "את", "אשתי", "ולמחר", "את", "אשתי:"]
def context85bp15 : List String := ["תא", "שמע", "דאתקין", "רבא", "בגיטי", "איך", "פלניא", "בר", "פלניא", "פטר", "ותריך", "ית", "פלוניתא", "אינתתיה", "דהות", "אינתתיה", "מן", "קדם", "דנא", "מיומא", "דנן", "ולעלם", "ואילו", "ודן", "לא", "קאמר"]


def released (duration : Option Nat) (day : Nat) := match duration with
  | none => True
  | some n => day < n

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context86ap1.drop 3).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context86ap1.drop 4).take 2 = ["מרב", "נחמן"]) else
  false

theorem unbounded :
    ((context85bp15.drop 19).take 3 = ["מיומא", "דנן", "ולעלם"] ∧
     (words.drop 0).take 1 = ["ולעלם"]) ∧
    (∀ d, released none d → released none (d+1)) := by
  refine ⟨by decide, ?_⟩
  intro d _
  trivial

theorem temporary :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context86ap1.drop 7).take 7 = ["היום", "אי", "את", "אשתי", "ולמחר", "את", "אשתי:"] ∧
     (words.drop 0).take 1 = ["ולעלם"]) ∧
    (released (some 1) 0 ∧ ¬ released (some 1) 1 ∧ released none 1) := by
  refine ⟨by decide, ?_⟩
  simp [released]

end Talmud.NoRestorationTomorrow
