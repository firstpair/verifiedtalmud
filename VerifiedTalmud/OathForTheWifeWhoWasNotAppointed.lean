import VerifiedTalmud.Catalog
/-! 86b:10–11. The first flag marks a wife he set up as storekeeper or steward, the second Rabbi Eliezer’s view (Rabbi Eliezer ben Hyrcanus, the Tanna of the mishna). On the first view only an appointed wife may be made to swear. Every wife was a steward for an hour over her spindle and dough, so he may make her swear even if he never appointed her; the Gemara concludes that this is so from the outset. -/
namespace Talmud.OathForTheWifeWhoWasNotAppointed
open Catalog

def paragraph10 : List String := ["ת\"ש", "הרי", "שלא", "פטר", "את", "אשתו", "מן", "הנדר", "ומן", "השבועה", "והושיבה", "חנוונית", "או", "שמינה", "אפוטרופיא", "הרי", "זה", "משביעה", "כל", "זמן", "שירצה", "לא", "הושיבה", "חנוונית", "ולא", "מינה", "אפוטרופיא", "אינו", "יכול", "להשביעה"]
def paragraph11 : List String := ["רבי", "אליעזר", "אומר", "אע\"פ", "שלא", "הושיבה", "חנוונית", "ולא", "מינה", "אפוטרופיא", "הרי", "זה", "משביעה", "כל", "זמן", "שירצה", "שאין", "לך", "אשה", "שלא", "נעשית", "אפוטרופיא", "שעה", "אחת", "בחיי", "בעלה", "על", "פילכה", "ועל", "עיסתה", "אמרו", "לו", "אין", "אדם", "דר", "עם", "נחש", "בכפיפה", "שמע", "מינה", "לכתחלה", "שמע", "מינה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayAdjure (appointed eliezerView : Bool) : Bool := appointed || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 9 = ["לא", "הושיבה", "חנוונית", "ולא", "מינה", "אפוטרופיא", "אינו", "יכול", "להשביעה"]) ∧
    (mayAdjure true e = true ∧ mayAdjure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 46).take 8 = ["שאין", "לך", "אשה", "שלא", "נעשית", "אפוטרופיא", "שעה", "אחת"]) ∧
    (mayAdjure a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OathForTheWifeWhoWasNotAppointed
