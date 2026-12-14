import VerifiedTalmud.Catalog
/-! 100b:17–18. Let lo and hi denote the two birthdays plus one day on one calendar. Include both endpoints. The remaining time is measured in the same units. Restrict the comparison to age alone. The Sages do not distinguish these ages. For an ordered interval, the two outside cases exhaust its complement and cannot overlap. -/
namespace Talmud.MeirAgeBand
open Catalog

def paragraph17 : List String := ["ממאנת", "מי", "קא", "ילדה", "והתני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "שלש", "נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה", "קטנה", "שמא", "תתעבר", "ותמות", "מעוברת", "שמא", "תעשה", "עוברה", "סנדל", "מניקה", "שמא", "תגמול", "את", "בנה", "וימות", "ואיזו", "היא", "קטנה", "מבת", "אחת", "עשרה", "שנה", "ויום", "אחד", "עד", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד", "פחות", "מיכן", "או", "יתר", "על", "כן", "משמשת", "כדרכה", "והולכת", "דברי", "רבי", "מאיר"]
def paragraph18 : List String := ["וחכמים", "אומרים", "אחת", "זו", "ואחת", "זו", "משמשת", "כדרכה", "והולכת", "ומן", "השמים", "ירחמו", "שנאמר", "(תהלים", "קטז,", "ו)", "שומר", "פתאים", "ה'"]

def words : List String := paragraph17 ++ paragraph18
def inBand (age lo hi : Nat) := lo ≤ age ∧ age ≤ hi

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 59).take 1 = ["מאיר"]) else
  false

theorem textualCase (age lo hi : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 13 = ["מבת", "אחת", "עשרה", "שנה", "ויום", "אחד", "עד", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד"]) ∧
    (inBand age lo hi → (age - lo) + (hi - age) = hi - lo) := by
  refine ⟨by decide, ?_⟩
  unfold inBand
  omega

theorem consequence (lo hi age : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 48).take 6 = ["פחות", "מיכן", "או", "יתר", "על", "כן"] ∧
     (words.drop 60).take 9 = ["וחכמים", "אומרים", "אחת", "זו", "ואחת", "זו", "משמשת", "כדרכה", "והולכת"]) ∧
    (lo ≤ hi → (¬ inBand age lo hi ↔ (age < lo ∨ hi < age) ∧ ¬ (age < lo ∧ hi < age))) := by
  refine ⟨by decide, ?_⟩
  unfold inBand
  omega

end Talmud.MeirAgeBand
