import VerifiedTalmud.Catalog
/-! 50b:12. The first flag marks food that spoils, the second summer. Roasted grain and nuts may be thrown in summer but not in the rainy season. Fine cakes would be spoiled, so they are never thrown, in summer or in the rainy season. -/
namespace Talmud.NutsBeforeTheBrideInSummer
open Catalog

def words : List String := ["ת\"ר", "ממשיכין", "יין", "בצנורות", "לפני", "חתן", "ולפני", "כלה", "וזורקין", "לפניהם", "קליות", "ואגוזים", "בימות", "החמה", "אבל", "לא", "בימות", "הגשמים", "אבל", "לא", "גלוסקאות", "לא", "בימות", "החמה", "ולא", "בימות", "הגשמים:"]

abbrev mayThrow (perishable summer : Bool) : Bool := !perishable && summer

theorem textualCase  :
    ((words.drop 8).take 6 = ["וזורקין", "לפניהם", "קליות", "ואגוזים", "בימות", "החמה"]) ∧
    (mayThrow false true = true ∧ mayThrow false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 18).take 6 = ["אבל", "לא", "גלוסקאות", "לא", "בימות", "החמה"]) ∧
    (mayThrow true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NutsBeforeTheBrideInSummer
