import VerifiedTalmud.Catalog
/-! 20a:1. For indispensable rites both tests require prior sanctification of hands and feet. Only this prerequisite is modeled. The verse extends the requirement to rites that do not determine atonement. A difference appears only when such a rite lacks prior sanctification. -/
namespace Talmud.SanctificationForNonessentialRites
open Catalog

def words : List String := ["מהו", "דתימא", "הני", "מילי", "עבודה", "דמעכבא", "כפרה", "אבל", "עבודה", "דלא", "מעכבא", "כפרה", "לא", "קמ\"ל"]

abbrev proposal346 (necessary washed : Bool) := !necessary || washed
abbrev teaching346 (washed : Bool) := washed

theorem textualCase (w : Bool) :
    ((words.drop 2).take 5 = ["הני", "מילי", "עבודה", "דמעכבא", "כפרה"]) ∧
    (proposal346 true w = teaching346 w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n w : Bool) :
    ((words.drop 7).take 7 = ["אבל", "עבודה", "דלא", "מעכבא", "כפרה", "לא", "קמ\"ל"]) ∧
    (proposal346 n w ≠ teaching346 w ↔ n = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.SanctificationForNonessentialRites
