import VerifiedTalmud.Catalog
/-! 61a:13. In the reported test by Rabbi Yehoshua ben Ḥananya, a damp patch marks a place to investigate and a dry one does not. The account then describes what the investigation uncovered. Under the contrast drawn in the story, opposite moisture readings yield opposite classifications. The model describes this episode alone. -/
namespace Talmud.WetSheetsAtBeitHoron
open Catalog

def words : List String := ["תניא", "אבא", "שאול", "אומר", "מעשה", "בסלע", "בית", "חורון", "שהיו", "מחזיקין", "בה", "טומאה", "ולא", "יכלו", "חכמים", "לבדוק", "מפני", "שהיתה", "מרובה", "והיה", "שם", "זקן", "אחד", "ורבי", "יהושע", "בן", "חנניא", "שמו", "אמר", "להן", "הביאו", "לי", "סדינים", "הביאו", "לו", "סדינים", "ושראן", "במים", "ופרסן", "עליהם", "מקום", "טהרה", "יבש", "מקום", "טומאה", "לח", "ובדקו", "ומצאו", "בור", "גדול", "מלא", "עצמות"]

def agreesWith (wet suspect : Bool) := wet == suspect

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 4 = ["ורבי", "יהושע", "בן", "חנניא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 40).take 6 = ["מקום", "טהרה", "יבש", "מקום", "טומאה", "לח"] ∧
     (words.drop 46).take 6 = ["ובדקו", "ומצאו", "בור", "גדול", "מלא", "עצמות"]) ∧
    (agreesWith w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w a b : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 36).take 4 = ["ושראן", "במים", "ופרסן", "עליהם"] ∧
     (words.drop 40).take 6 = ["מקום", "טהרה", "יבש", "מקום", "טומאה", "לח"]) ∧
    (agreesWith w a = true → agreesWith (!w) b = true → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> cases b <;> decide

end Talmud.WetSheetsAtBeitHoron
