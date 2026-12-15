import VerifiedTalmud.Catalog
/-! 30b:8. Months are counted from Nisan, so Av is the fifth and Tishrei the seventh. The speaker, Rabban Shimon ben Gamliel, is left unnamed because the catalog has two entries and the mishna does not settle which. It brings pardon and forgiveness and is the day the last tablets were given, the tenth of the seventh month; an ordinary day is not joyful. -/
namespace Talmud.FifteenthOfAvAndYomKippur
open Catalog

def words : List String := ["א\"ר", "שמעון", "ב\"ג", "לא", "היו", "ימים", "טובים", "לישראל", "כחמשה", "עשר", "באב", "וכיוה\"כ:", "בשלמא", "יום", "הכפורים", "משום", "דאית", "ביה", "סליחה", "ומחילה", "יום", "שניתנו", "בו", "לוחות", "האחרונות"]

abbrev joyful (day month : Nat) : Bool := (day == 15 && month == 5) || (day == 10 && month == 7)

theorem textualCase  :
    ((words.drop 3).take 8 = ["לא", "היו", "ימים", "טובים", "לישראל", "כחמשה", "עשר", "באב"]) ∧
    (joyful 15 5 = true ∧ joyful 10 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["יום", "שניתנו", "בו", "לוחות", "האחרונות"]) ∧
    (joyful 10 7 = true ∧ joyful 14 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifteenthOfAvAndYomKippur
