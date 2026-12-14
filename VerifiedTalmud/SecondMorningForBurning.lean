import VerifiedTalmud.Catalog
/-! 4b:11–13. On the sixteenth, or on the seventeenth when the sixteenth falls on the Sabbath. Rabbi Yaakov, whose view is being explained, has namesakes and is not modeled. The offering is eaten on the night of the fifteenth, and the first morning is the festival day. The verse gives a second morning. Ḥizkiya is taken as the son of Rabbi Ḥiyya. -/
namespace Talmud.SecondMorningForBurning
open Catalog

def paragraph11 : List String := ["ורבי", "יעקב", "האי", "והנותר", "ממנו", "עד", "בקר", "באש", "תשרופו", "למאי", "אתא"]
def paragraph12 : List String := ["מיבעי", "ליה", "לכדתנן", "העצמות", "והגידין", "והנותר", "ישרפו", "בששה", "עשר", "חל", "ששה", "עשר", "להיות", "בשבת", "ישרפו", "בשבעה", "עשר", "לפי", "שאין", "דוחין", "לא", "את", "השבת", "ולא", "את", "יום", "טוב"]
def paragraph13 : List String := ["ואמר", "חזקיה", "וכן", "תנא", "דבי", "חזקיה", "מ\"ט", "אמר", "קרא", "(שמות", "יב,", "י)", "והנותר", "ממנו", "עד", "בקר", "באש", "תשרופו", "בא", "הכתוב", "ליתן", "בוקר", "שני", "לשריפתו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev burnDay (sixteenthIsSabbath : Bool) : Nat := if sixteenthIsSabbath then 17 else 16

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 38).take 2 = ["ואמר", "חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 17).take 11 = ["ישרפו", "בששה", "עשר", "חל", "ששה", "עשר", "להיות", "בשבת", "ישרפו", "בשבעה", "עשר"]) ∧
    (burnDay false = 16 ∧ burnDay true = 17) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f s : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 56).take 6 = ["בא", "הכתוב", "ליתן", "בוקר", "שני", "לשריפתו"]) ∧
    (f = 15 → s = f + 1 → s = 16) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecondMorningForBurning
