import VerifiedTalmud.Catalog
/-! 8a:6–8. Rabbi Ami reads the verse about the serpent of a generation whose heavens are shut for lack of those who whisper prayer. The pious one then prays much for him. -/
namespace Talmud.WhisperersAndThePiousOne
open Catalog

def paragraph6 : List String := ["ואמר", "ר'", "אמי", "מאי", "דכתיב", "(קהלת", "י,", "יא)", "אם", "ישוך", "הנחש", "בלא", "לחש", "ואין", "יתרון", "לבעל", "הלשון", "אם", "ראית", "דור", "שהשמים", "משתכין", "כנחשת", "מלהוריד", "טל", "ומטר", "בשביל", "לוחשי", "לחישות", "שאין", "בדור"]
def paragraph7 : List String := ["מאי", "תקנתן", "ילכו", "אצל", "מי", "שיודע", "ללחוש", "דכתיב", "(איוב", "לו,", "לג)", "יגיד", "עליו", "רעו", "ואין", "יתרון", "לבעל", "הלשון", "ומי", "שאפשר", "לו", "ללחוש", "ואינו", "לוחש", "מה", "הנאה", "יש", "לו"]
def paragraph8 : List String := ["ואם", "לחש", "ולא", "נענה", "מאי", "תקנתיה", "ילך", "אצל", "חסיד", "שבדור", "וירבה", "עליו", "בתפלה", "שנאמר", "(איוב", "לו,", "לב)", "ויצו", "עליה", "במפגיע", "ואין", "פגיעה", "אלא", "תפלה", "שנאמר", "(ירמיהו", "ז,", "טז)", "ואתה", "אל", "תתפלל", "בעד", "העם", "הזה", "ואל", "תשא", "בעדם", "רנה", "ותפלה", "ואל", "תפגע", "בי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev benefit (ableToWhisper whispers : Bool) := ableToWhisper && whispers
abbrev goesToPious (whispered answered : Bool) := whispered && !answered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 3 = ["אמי", "מאי", "דכתיב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 26).take 5 = ["בשביל", "לוחשי", "לחישות", "שאין", "בדור"] ∧
     (words.drop 49).take 10 = ["ומי", "שאפשר", "לו", "ללחוש", "ואינו", "לוחש", "מה", "הנאה", "יש", "לו"]) ∧
    (benefit true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 59).take 10 = ["ואם", "לחש", "ולא", "נענה", "מאי", "תקנתיה", "ילך", "אצל", "חסיד", "שבדור"]) ∧
    (goesToPious w a = true ↔ w = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.WhisperersAndThePiousOne
