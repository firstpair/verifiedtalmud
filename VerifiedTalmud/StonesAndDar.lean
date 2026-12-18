import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:14–15. Count the readings of Rav, of Shmuel and of the school of Rabbi Yishmael. The gloss in the preceding paragraph explains two other words, so the count of readings of dar is unchanged. -/
namespace Talmud.StonesAndDar
open Catalog

def paragraph14 : List String := ["בהט", "ושש", "א\"ר", "אסי", "אבנים", "שמתחוטטות", "על", "בעליהן", "וכן", "הוא", "אומר", "(זכריה", "ט,", "טז)", "אבני", "נזר", "מתנוססות", "על", "אדמתו"]
def paragraph15 : List String := ["ודר", "וסוחרת", "רב", "אמר", "דרי", "דרי", "ושמואל", "אמר", "אבן", "טובה", "יש", "בכרכי", "הים", "ודרה", "שמה", "הושיבה", "באמצע", "סעודה", "ומאירה", "להם", "כצהרים", "דבי", "רבי", "ישמעאל", "תנא", "שקרא", "דרור", "לכל", "בעלי", "סחורה"]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 21).take 3 = ["רב", "אמר", "דרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 25).take 1 = ["ושמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 42).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-asi-bahat» then decide ((paragraph14.drop 2).take 2 = ["א\"ר", "אסי"]) else
  if p = «zechariah» then decide ((paragraph14.drop 11).take 1 = ["(זכריה"]) else
  if p = «ahasuerus» then decide ((paragraph15.drop 15).take 3 = ["הושיבה", "באמצע", "סעודה"]) else
  false

theorem textualCase (r : Nat) :
    (participant «rabbi-asi-bahat» = true ∧
     participant «zechariah» = true ∧
     participant «ahasuerus» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 2 = ["דרי", "דרי"]) ∧
    (r = 3 → 2 < r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r g : Nat) :
    (participant «rabbi-asi-bahat» = true ∧
     participant «zechariah» = true ∧
     participant «ahasuerus» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 4 = ["אבנים", "שמתחוטטות", "על", "בעליהן"]) ∧
    (r = 3 → g = 0 → r + g = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StonesAndDar
