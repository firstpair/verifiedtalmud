import VerifiedTalmud.Catalog
/-! 8b:8–9. The first flag says the case is one where the levirate mitzva applies, the second that the woman is the rival wife rather than the forbidden relative herself. On this reading both are forbidden where there is no mitzva and both permitted where there is. The verse “to uncover her nakedness” speaks of one woman forbidden alone, but on the proposed reading the relative and her rival always share one status, so no such case exists. The reply is attributed to Rav Kahana, who is left unnamed here because the catalog does not yet separate the Rav Kahanas. -/
namespace Talmud.RavAshiWithHerPermits
open Catalog

def paragraph8 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "ממאי", "דהאי", "עליה", "לאיסורא", "דלמא", "להתירא", "וה\"ק", "רחמנא", "אשה", "אל", "אחותה", "לא", "תקח", "לצרור", "לא", "היא", "ולא", "צרתה", "שלא", "במקום", "עליה", "אבל", "במקום", "עליה", "שתיהן", "מותרות"]
def paragraph9 : List String := ["א\"כ", "לגלות", "ערוה", "דחדא", "היכי", "משכחת", "לה", "אי", "במקום", "מצוה", "שתיהן", "מותרות", "אי", "שלא", "במקום", "מצוה", "שתיהן", "אסורות:"]

def words : List String := paragraph8 ++ paragraph9
abbrev permittedOnAshiReading (mitzvaPlace isRival : Bool) : Bool := mitzvaPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 3 = ["רב", "אשי", "לרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 23).take 8 = ["שלא", "במקום", "עליה", "אבל", "במקום", "עליה", "שתיהן", "מותרות"]) ∧
    (permittedOnAshiReading true r = true ∧ permittedOnAshiReading false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 32).take 6 = ["לגלות", "ערוה", "דחדא", "היכי", "משכחת", "לה"]) ∧
    (permittedOnAshiReading m true = permittedOnAshiReading m false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavAshiWithHerPermits
