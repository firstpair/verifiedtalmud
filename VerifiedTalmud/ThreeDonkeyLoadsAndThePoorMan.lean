import VerifiedTalmud.Catalog
/-! 21a:9–10. One load each of food, drink and delicacies. The teacher, whom the students address as Rabbi, is not named in these paragraphs. He cursed his eyes, hands and legs, three limbs, and was settled only after a fourth curse covering his whole body. -/
namespace Talmud.ThreeDonkeyLoadsAndThePoorMan
open Catalog

def paragraph9 : List String := ["אמרו", "לו", "תלמידיו", "רבי", "וכי", "מאחר", "שצדיק", "גמור", "אתה", "למה", "עלתה", "לך", "כך", "אמר", "להם", "בניי", "אני", "גרמתי", "לעצמי", "שפעם", "אחת", "הייתי", "מהלך", "בדרך", "לבית", "חמי", "והיה", "עמי", "משוי", "ג'", "חמורים", "אחד", "של", "מאכל", "ואחד", "של", "משתה", "ואחד", "של", "מיני", "מגדים", "בא", "עני", "אחד", "ועמד", "לי", "בדרך", "ואמר", "לי", "רבי", "פרנסני", "אמרתי", "לו", "המתן", "עד", "שאפרוק", "מן", "החמור", "לא", "הספקתי", "לפרוק", "מן", "החמור", "עד", "שיצתה", "נשמתו"]
def paragraph10 : List String := ["הלכתי", "ונפלתי", "על", "פניו", "ואמרתי", "עיני", "שלא", "חסו", "על", "עיניך", "יסומו", "ידיי", "שלא", "חסו", "על", "ידיך", "יתגדמו", "רגליי", "שלא", "חסו", "על", "רגליך", "יתקטעו", "ולא", "נתקררה", "דעתי", "עד", "שאמרתי", "כל", "גופי", "יהא", "מלא", "שחין", "אמרו", "לו", "אוי", "לנו", "שראינוך", "בכך", "אמר", "להם", "אוי", "לי", "אם", "לא", "ראיתוני", "בכך"]

def words : List String := paragraph9 ++ paragraph10
abbrev loads (food drink delicacies : Nat) : Nat := food + drink + delicacies
abbrev curses (limbs wholeBody : Nat) : Nat := limbs + wholeBody

theorem textualCase (f d s : Nat) :
    ((words.drop 26).take 15 = ["והיה", "עמי", "משוי", "ג'", "חמורים", "אחד", "של", "מאכל", "ואחד", "של", "משתה", "ואחד", "של", "מיני", "מגדים"]) ∧
    (f = 1 → d = 1 → s = 1 → loads f d s = 3) := by
  refine ⟨by decide, ?_⟩
  unfold loads
  omega

theorem consequence (l b : Nat) :
    ((words.drop 71).take 6 = ["עיני", "שלא", "חסו", "על", "עיניך", "יסומו"]) ∧
    (l = 3 → b = 1 → curses l b = 4) := by
  refine ⟨by decide, ?_⟩
  unfold curses
  omega

end Talmud.ThreeDonkeyLoadsAndThePoorMan
