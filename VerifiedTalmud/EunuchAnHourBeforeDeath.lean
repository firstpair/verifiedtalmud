import VerifiedTalmud.Catalog
/-! 79b:19–21. The flags mark that the man was sterile at his death and that he was ever fertile. Every dying man loses fertility an hour before death; if that disqualified, no widow would be fit for the levir, so only one never fertile is disqualified. The flags mark the view of Rabbi Eliezer in the mishna (a eunuch made by man is disqualified though he had a fertile hour) and that the man had such an hour. On that view Rava’s answer refutes the ruling. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus, the mishna’s Tanna. -/
namespace Talmud.EunuchAnHourBeforeDeath
open Catalog

def paragraph19 : List String := ["איקרי", "כאן", "(דברים", "כה,", "ז)", "להקים", "לאחיו", "שם", "והא", "לאו", "בר", "הכי", "הוא"]
def paragraph20 : List String := ["אמר", "רבא", "אם", "כן", "אין", "לך", "אשה", "שכשרה", "ליבם", "שלא", "נעשה", "בעלה", "סריס", "חמה", "שעה", "אחת", "קודם", "למיתתו"]
def paragraph21 : List String := ["לר'", "אליעזר", "פירוקא", "דרבא", "פירכא", "היא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev disqualified (sterileAtDeath everFertile : Bool) : Bool := sterileAtDeath && !everFertile
abbrev ravaRefuted (eliezerView hadFertileHour : Bool) : Bool := eliezerView && hadFertileHour

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 2 = ["לר'", "אליעזר"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["אם", "כן", "אין", "לך", "אשה", "שכשרה", "ליבם"]) ∧
    (disqualified s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (e h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 4 = ["פירוקא", "דרבא", "פירכא", "היא"]) ∧
    (ravaRefuted e h = true ↔ e = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.EunuchAnHourBeforeDeath
