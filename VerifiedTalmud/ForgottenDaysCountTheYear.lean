import VerifiedTalmud.Catalog
/-! 5b:23–24. The spies sinned forty days and were punished forty years: one who sins even one day in a year is reckoned as if he sinned the whole year. The first number is the days of the year, the second the days he sinned. Beit Shammai’s definition: one who cannot ride on his father’s shoulders up to the Temple Mount. The first flag marks a child who can ride, the second an adult. Rabbi Zeira then objects to this definition. -/
namespace Talmud.ForgottenDaysCountTheYear
open Catalog

def paragraph23 : List String := ["וכן", "במדת", "פורענות", "דכתיב", "(במדבר", "יד,", "לד)", "במספר", "הימים", "אשר", "תרתם", "את", "הארץ", "וכי", "ארבעים", "שנה", "חטאו", "והלא", "ארבעים", "יום", "חטאו", "אלא", "לומר", "לך", "כל", "העובר", "עבירה", "אפי'", "יום", "אחד", "בשנה", "מעלה", "עליו", "הכתוב", "כאילו", "עבר", "כל", "השנה", "כולה:"]
def paragraph24 : List String := ["אי", "זהו", "קטן", "כל", "שאינו", "יכול", "לרכוב", "על", "כתפו", "של", "אביו:", "מתקיף", "לה", "רבי", "זירא"]

def words : List String := paragraph23 ++ paragraph24
abbrev countedDays (daysInYear sinnedDays : Nat) : Nat := if sinnedDays = 0 then 0 else daysInYear
abbrev obligated (canRide adult : Bool) : Bool := canRide || adult

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 50).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 31).take 7 = ["מעלה", "עליו", "הכתוב", "כאילו", "עבר", "כל", "השנה"]) ∧
    (countedDays d (n + 1) = d) := by
  refine ⟨by decide, ?_⟩
  unfold countedDays
  split <;> omega

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 42).take 6 = ["כל", "שאינו", "יכול", "לרכוב", "על", "כתפו"]) ∧
    (obligated false false = false ∧ obligated true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ForgottenDaysCountTheYear
