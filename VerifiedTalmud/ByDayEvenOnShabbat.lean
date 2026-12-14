import VerifiedTalmud.Catalog
/-! 132a:13–14. The first flag marks a commandment stated with “on the day”, the second that this word is needed to exclude the night. For circumcision the night is excluded by another verse, so “on the day” teaches that it applies even on Shabbat. Their “on the day” is needed to teach day and not night, so it is not free to teach that they override Shabbat. -/
namespace Talmud.ByDayEvenOnShabbat
open Catalog

def paragraph13 : List String := ["ור'", "יוחנן", "אמר", "אמר", "קרא", "ביום", "ביום", "אפילו", "בשבת"]
def paragraph14 : List String := ["אמר", "ליה", "ריש", "לקיש", "לרבי", "יוחנן", "אלא", "מעתה", "מחוסרי", "כפרה", "דכתיב", "בהו", "ביום", "הכי", "נמי", "דדחו", "שבת", "ההוא", "מיבעי", "ליה", "ביום", "ולא", "בלילה"]

def words : List String := paragraph13 ++ paragraph14
abbrev overridesShabbat (saysOnTheDay neededForDayNotNight : Bool) : Bool := saysOnTheDay && !neededForDayNotNight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ור'", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 4 = ["אמר", "ליה", "ריש", "לקיש"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 4 = ["ביום", "ביום", "אפילו", "בשבת"]) ∧
    (overridesShabbat true false = true ∧ overridesShabbat false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 7 = ["אלא", "מעתה", "מחוסרי", "כפרה", "דכתיב", "בהו", "ביום"]) ∧
    (overridesShabbat d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ByDayEvenOnShabbat
