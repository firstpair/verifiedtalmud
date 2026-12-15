import VerifiedTalmud.Catalog
/-! 6b:9–10. A student in Rabbi Yishmael’s name: one would hear that execution is on weekdays and on Shabbat, as long as the verse “you shall not kindle” is not applied to the court. The first flag marks Shabbat, the second that the verse applies to the court’s habitations. With it the court does not execute on Shabbat. -/
namespace Talmud.NoExecutionsOnShabbat
open Catalog

def paragraph9 : List String := ["משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד", "לפי", "שנאמר", "(דברים", "כא,", "כב)", "וכי", "יהיה", "באיש", "חטא", "משפט", "מות", "והומת", "שומע", "אני", "בין", "בחול", "בין", "בשבת", "ומה", "אני", "מקיים", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "ב\"ד", "או", "אינו", "אלא", "אפילו", "מיתת", "ב\"ד", "ומה", "אני", "מקיים", "והומת", "בחול", "ולא", "בשבת"]
def paragraph10 : List String := ["או", "אינו", "אלא", "אפילו", "בשבת", "ת\"ל", "לא", "תבערו", "אש", "בכל", "מושבותיכם", "ולהלן", "הוא", "אומר", "(במדבר", "לה,", "כט)", "והיו", "אלה", "לכם", "לחוקת", "משפט", "לדורותיכם", "בכל", "מושבותיכם"]

def words : List String := paragraph9 ++ paragraph10
abbrev executeOn (shabbat verseApplies : Bool) : Bool := !shabbat || !verseApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 6 = ["שומע", "אני", "בין", "בחול", "בין", "בשבת"]) ∧
    (executeOn true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 57).take 5 = ["לא", "תבערו", "אש", "בכל", "מושבותיכם"]) ∧
    (executeOn s v = false ↔ s = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.NoExecutionsOnShabbat
