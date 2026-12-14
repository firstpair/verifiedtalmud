import VerifiedTalmud.Catalog
/-! 8a:13–16. The first flag marks a curse greater than that of cattle, the second that wild beasts rank below cattle. When both hold, the curse over beasts already follows, so the added words must teach something else. The donkey, a domestic animal, carries twelve months (from the baraita); the snake was cursed sevenfold beyond it, giving eighty-four months, seven years. -/
namespace Talmud.SnakeCursedSevenFold
open Catalog

def paragraph13 : List String := ["בהמה", "דקה", "טהורה", "לחמשה", "חדשים", "וכנגדן", "באילן", "גפן", "בהמה", "גסה", "טמאה", "לשנים", "עשר", "חודש", "וכנגדו", "באילן", "דקל", "טהורה", "לתשעה", "חדשים", "וכנגדה", "באילן", "זית", "הזאב", "והארי", "והדוב", "והנמר", "והברדלס", "והפיל", "והקוף", "והקיפוף", "לשלש", "שנים", "וכנגדן", "באילן", "בנות", "שוח"]
def paragraph14 : List String := ["אפעה", "לשבעים", "שנה", "וכנגדו", "באילן", "חרוב", "חרוב", "זה", "משעת", "נטיעתו", "עד", "שעת", "גמר", "פירותיו", "שבעים", "שנה", "וימי", "עיבורו", "שלש", "שנים", "נחש", "לשבע", "שנים", "ולאותו", "רשע", "לא", "מצינו", "חבר", "ויש", "אומרים", "מוכססים"]
def paragraph15 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "ומטו", "בה", "משום", "דר'", "יהושע", "בן", "חנניא", "שנאמר", "(בראשית", "ג,", "יד)", "ארור", "אתה", "מכל", "הבהמה", "ומכל", "חית", "השדה", "אם", "מבהמה", "נתקללה", "מחיה", "לא", "כ\"ש"]
def paragraph16 : List String := ["אלא", "לומר", "לך", "כשם", "שנתקללה", "הבהמה", "מחיה", "אחד", "לשבעה", "ומאי", "ניהו", "חמור", "מחתול", "כך", "נתקלל", "הוא", "מבהמה", "אחת", "לשבע", "דהוה", "ליה", "שב", "שני"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev implied (fromCattle beastsBelowCattle : Bool) := fromCattle && beastsBelowCattle
abbrev snakeMonths (cattleMonths : Nat) : Nat := 7 * cattleMonths

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 71).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 73).take 4 = ["יהודה", "אמר", "רב", "ומטו"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 80).take 3 = ["יהושע", "בן", "חנניא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 87).take 7 = ["ארור", "אתה", "מכל", "הבהמה", "ומכל", "חית", "השדה"]) ∧
    (implied true true = true ∧ implied false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 113).take 6 = ["כך", "נתקלל", "הוא", "מבהמה", "אחת", "לשבע"]) ∧
    (g = 12 → snakeMonths g / 12 = 7) := by
  refine ⟨by decide, ?_⟩
  unfold snakeMonths
  omega

end Talmud.SnakeCursedSevenFold
