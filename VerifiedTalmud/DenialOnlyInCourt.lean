import VerifiedTalmud.Catalog
/-! 32a:10–12. Each adjuration counts once. Abaye limits liability to a place where their testimony would bind the other party to pay, which is the court. -/
namespace Talmud.DenialOnlyInCourt
open Catalog

def paragraph10 : List String := ["השביע", "עליהן", "חמשה", "פעמים", "כו':"]
def paragraph11 : List String := ["מנלן", "דאכפירה", "בב\"ד", "הוא", "דמחייבי", "אחוץ", "לב\"ד", "לא", "מחייבי"]
def paragraph12 : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "ונשא", "עונו", "לא", "אמרתי", "לך", "אלא", "במקום", "שאילו", "מגיד", "זה", "מתחייב", "זה", "ממון"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev liable (denied inCourt : Bool) := denied && inCourt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 4 = ["אמר", "אביי", "אמר", "קרא"]) else
  false

theorem textualCase (each : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["השביע", "עליהן", "חמשה", "פעמים"]) ∧
    (each = 1 → 5 * each = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 8 = ["אלא", "במקום", "שאילו", "מגיד", "זה", "מתחייב", "זה", "ממון"]) ∧
    (liable d c = true ↔ d = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.DenialOnlyInCourt
