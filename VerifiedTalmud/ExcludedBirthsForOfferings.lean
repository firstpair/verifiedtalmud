import VerifiedTalmud.Catalog
/-! 38b:1–2. The first flag marks a normal birth, the second a mother alive at the birth. An animal born by caesarean section is excluded. An orphan, whose mother died at the end of the birth, is excluded. -/
namespace Talmud.ExcludedBirthsForOfferings
open Catalog

def paragraph1 : List String := ["(ויקרא", "כב,", "כז)", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה", "כי", "יולד", "פרט", "ליוצא", "דופן", "שבעת", "ימים", "פרט", "למחוסר", "זמן", "תחת", "אמו", "פרט", "ליתום"]
def paragraph2 : List String := ["האי", "יתום", "ה\"ד", "אילימא", "דילידתיה", "אמיה", "והדר", "מתה", "לעולם", "תיחי", "ותיזיל", "אלא", "דמתה", "והדר", "ילידתיה", "מכי", "יולד", "נפקא"]

def words : List String := paragraph1 ++ paragraph2
abbrev fit (bornNormally motherAlive : Bool) : Bool := bornNormally && motherAlive

theorem textualCase (m : Bool) :
    ((words.drop 11).take 5 = ["כי", "יולד", "פרט", "ליוצא", "דופן"]) ∧
    (fit false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 4 = ["תחת", "אמו", "פרט", "ליתום"]) ∧
    (fit b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ExcludedBirthsForOfferings
