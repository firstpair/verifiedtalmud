import VerifiedTalmud.Catalog
/-! 11b:20. On a weekday three: True and Firm, the Service and the priestly blessing; on Shabbat one more for the departing watch: four. The Ten Commandments, Shema, “And it shall be if you hearken” and “And He said”: four passages, one each. -/
namespace Talmud.BlessingsOfThePriestsInTheMorning
open Catalog

def words : List String := ["תנן", "התם", "אמר", "להם", "הממונה", "ברכו", "ברכה", "אחת", "והם", "ברכו", "וקראו", "עשרת", "הדברות", "שמע", "והיה", "אם", "שמוע", "ויאמר", "וברכו", "את", "העם", "ג'", "ברכות", "אמת", "ויציב", "ועבודה", "וברכת", "כהנים", "ובשבת", "מוסיפין", "ברכה", "אחת", "למשמר", "היוצא"]

abbrev blessingsAfter (weekday shabbatExtra : Nat) : Nat := weekday + shabbatExtra
abbrev passagesRead (decalogue shema vehaya vayomer : Nat) : Nat := decalogue + shema + vehaya + vayomer

theorem textualCase (w s : Nat) :
    ((words.drop 18).take 14 = ["וברכו", "את", "העם", "ג'", "ברכות", "אמת", "ויציב", "ועבודה", "וברכת", "כהנים", "ובשבת", "מוסיפין", "ברכה", "אחת"]) ∧
    (w = 3 → s = 1 → blessingsAfter w s = 4) := by
  refine ⟨by decide, ?_⟩
  unfold blessingsAfter
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 10).take 8 = ["וקראו", "עשרת", "הדברות", "שמע", "והיה", "אם", "שמוע", "ויאמר"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → passagesRead a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold passagesRead
  omega

end Talmud.BlessingsOfThePriestsInTheMorning
