import VerifiedTalmud.Catalog
/-! 82b:1–4. Asked. Two. -/
namespace Talmud.YouShallNotSlaughterPlural
open Catalog

def paragraph1 : List String := ["האי", "מיבעי", "ליה", "לגופיה", "א\"כ", "ליכתוב", "לא", "תשחוט", "מאי", "לא", "תשחטו"]
def paragraph2 : List String := ["ואכתי", "מיבעי", "ליה", "דאי", "כתב", "רחמנא", "לא", "תשחוט", "ה\"א", "חד", "אין", "תרי", "לא"]
def paragraph3 : List String := ["כתב", "רחמנא", "לא", "תשחטו", "ואפילו", "תרי", "אם", "כן", "לכתוב", "לא", "ישחטו"]
def paragraph4 : List String := ["מאי", "לא", "תשחטו", "שמע", "מינה", "תרתי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev two5219 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["א\"כ", "ליכתוב", "לא", "תשחוט", "מאי", "לא", "תשחטו"]) ∧
    (two5219 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 6 = ["מאי", "לא", "תשחטו", "שמע", "מינה", "תרתי:"]) ∧
    (two5219 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YouShallNotSlaughterPlural
