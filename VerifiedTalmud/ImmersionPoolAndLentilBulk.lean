import VerifiedTalmud.Catalog
/-! 11a:12–15. A cubit by a cubit with a height of three cubits, which the Sages set at forty se’a. Touching part defiles only when the part is “like the whole”, fixed by the Sages at a lentil-bulk; the second flag marks that size. Rabbi Yose son of Rabbi Yehuda’s larger measure is not modeled. -/
namespace Talmud.ImmersionPoolAndLentilBulk
open Catalog

def paragraph12 : List String := ["טהרות:", "מיכתב", "כתיבן", "לא", "נצרכא", "אלא", "לשיעור", "מקוה", "דלא", "כתיבא", "דתניא", "(ויקרא", "טו,", "ו)", "ורחץ", "(את", "בשרו)", "במים", "במי", "מקוה", "את", "כל", "בשרו", "מים", "שכל", "גופו", "עולה", "בהן", "וכמה", "הן", "אמה", "על", "אמה", "ברום", "שלש", "אמות", "ושיערו", "חכמים", "מי", "מקוה", "ארבעים", "סאה:"]
def paragraph13 : List String := ["טמאות:", "מיכתב", "כתיבן", "לא", "נצרכא", "אלא", "לכעדשה", "מן", "השרץ", "דלא", "כתיבא", "דתניא", "(ויקרא", "יא,", "לב)", "בהם"]
def paragraph14 : List String := ["יכול", "בכולן", "תלמוד", "לומר", "מהם", "יכול", "במקצתן", "ת\"ל", "בהם"]
def paragraph15 : List String := ["הא", "כיצד", "עד", "שיגיע", "במקצתו", "שהוא", "ככולו", "שיערו", "חכמים", "בכעדשה", "שכן", "חומט", "תחלתו", "בכעדשה", "רבי", "יוסי", "בר'", "יהודה", "אומר", "כזנב", "הלטאה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev volume (l w h : Nat) := l * w * h
abbrev defiles (touchedPart lentilBulk : Bool) := touchedPart && lentilBulk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 81).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 30).take 6 = ["אמה", "על", "אמה", "ברום", "שלש", "אמות"]) ∧
    (volume 1 1 3 = h → h = 3) := by
  refine ⟨by decide, ?_⟩
  unfold volume
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 74).take 3 = ["שיערו", "חכמים", "בכעדשה"]) ∧
    (defiles true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ImmersionPoolAndLentilBulk
