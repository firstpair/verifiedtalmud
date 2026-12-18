import VerifiedTalmud.Catalog
/-! 107a:1–4. For an otherwise eligible first refusal, Beit Hillel allows either choice on all four axes. Beit Shammai requires betrothal, husband, presence and court together. Assume each successive marriage is otherwise eligible and she remains a minor. Within the illustrated range compare repeated refusal with the requirement to wait after one. -/
namespace Talmud.FourConditionsOnRefusal
open Catalog

def paragraph1 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "ממאנין", "אלא", "ארוסות", "ובית", "הלל", "אומרים", "ארוסות", "ונשואות"]
def paragraph2 : List String := ["ב\"ש", "אומרים", "בבעל", "ולא", "ביבם", "וב\"ה", "אומרים", "בבעל", "וביבם"]
def paragraph3 : List String := ["ב\"ש", "אומרים", "בפניו", "ובית", "הלל", "אומרים", "בפניו", "ושלא", "בפניו", "ב\"ש", "אומרים", "בב\"ד", "וב\"ה", "אומרים", "בב\"ד", "ושלא", "בב\"ד"]
def paragraph4 : List String := ["אמרו", "להם", "ב\"ה", "לבית", "שמאי", "ממאנת", "והיא", "קטנה", "אפילו", "ד'", "וה'", "פעמים", "אמרו", "להם", "ב\"ש", "אין", "בנות", "ישראל", "הפקר", "אלא", "ממאנת", "וממתנת", "עד", "שתגדיל", "ותמאן", "ותנשא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev strict1945 (betrothed husband present court : Bool) := betrothed && husband && present && court

theorem textualCase (b h p c : Bool) :
    ((words.drop 4).take 4 = ["אין", "ממאנין", "אלא", "ארוסות"] ∧
     (words.drop 15).take 3 = ["בבעל", "ולא", "ביבם"] ∧
     (words.drop 28).take 3 = ["בפניו", "ושלא", "בפניו"] ∧
     (words.drop 36).take 3 = ["בב\"ד", "ושלא", "בב\"ד"]) ∧
    (strict1945 b h p c ≠ true ↔ b = false ∨ h = false ∨ p = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> cases p <;> cases c <;> decide

theorem consequence (n : Nat) :
    ((words.drop 47).take 4 = ["אפילו", "ד'", "וה'", "פעמים"] ∧
     (words.drop 59).take 4 = ["ממאנת", "וממתנת", "עד", "שתגדיל"]) ∧
    (1 ≤ n → n ≤ 5 → (min n 1 < n ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourConditionsOnRefusal
