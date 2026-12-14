import VerifiedTalmud.Catalog
/-! 8b:4–5. The death is counted as day one. Yehuda bar Naḥmani, his disseminator, has no catalog entry. The flags mark a decree sealed for good and foul speech. Rav Ḥanan bar Rav is linked to the catalog entry spelled Rav Ḥanan bar Rava, to whom the parallel statement is attributed. -/
namespace Talmud.ComfortingOnTheSecondDay
open Catalog

def paragraph4 : List String := ["כי", "הא", "דרב", "חייא", "בר", "אבא", "מקרי", "בניה", "דריש", "לקיש", "הוה", "ואמרי", "לה", "מתני", "בריה", "דריש", "לקיש", "הוה", "שכיב", "ליה", "ינוקא", "יומא", "קמא", "לא", "אזל", "לגביה", "למחר", "דבריה", "ליהודה", "בר", "נחמני", "מתורגמניה", "אמר", "ליה", "קום", "אימא", "מלתא", "כל", "קביל", "ינוקא", "פתח", "ואמר", "(דברים", "לב,", "יט)", "וירא", "ה'", "וינאץ", "מכעס", "בניו", "ובנותיו", "דור", "שאבות", "מנאצים", "להקב\"ה", "כועס", "על", "בניהם", "ועל", "בנותיהם", "ומתים", "כשהם", "קטנים"]
def paragraph5 : List String := ["ואיכא", "דאמרי", "בחור", "הוה", "והכי", "קאמר", "ליה", "(ישעיהו", "ט,", "טז)", "על", "כן", "על", "בחוריו", "לא", "ישמח", "ה'", "ואת", "יתומיו", "ואת", "אלמנותיו", "לא", "ירחם", "כי", "כולו", "חנף", "ומרע", "וכל", "פה", "דובר", "נבלה", "בכל", "זאת", "לא", "שב", "אפו", "ועוד", "ידו", "נטויה", "מאי", "ועוד", "ידו", "נטויה", "אמר", "רב", "חנן", "בר", "רב", "הכל", "יודעין", "כלה", "למה", "נכנסה", "לחופה", "אלא", "כל", "המנבל", "פיו", "ומוציא", "דבר", "נבלה", "מפיו", "אפילו", "נחתם", "לו", "גזר", "דינו", "של", "שבעים", "שנה", "לטובה", "נהפך", "עליו", "לרעה"]

def words : List String := paragraph4 ++ paragraph5
abbrev decreeHolds (sealedForGood foulSpeech : Bool) := sealedForGood && !foulSpeech

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 4 = ["דרב", "חייא", "בר", "אבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["דריש", "לקיש"]) else
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 106).take 5 = ["אמר", "רב", "חנן", "בר", "רב"]) else
  false

theorem textualCase (death visit : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 21).take 6 = ["יומא", "קמא", "לא", "אזל", "לגביה", "למחר"]) ∧
    (death = 1 → visit = death + 1 → visit = 2 ∧ death < visit) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s f : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 128).take 9 = ["גזר", "דינו", "של", "שבעים", "שנה", "לטובה", "נהפך", "עליו", "לרעה"]) ∧
    (decreeHolds s f = true ↔ (s = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.ComfortingOnTheSecondDay
