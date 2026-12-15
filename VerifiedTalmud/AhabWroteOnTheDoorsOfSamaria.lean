import VerifiedTalmud.Catalog
/-! 102b:17–18. The first flag marks the denial, the second that he wrote it on the doors of Samaria. Rabbi Yoḥanan reads “did more to provoke” as that inscription. The first flag marks excising the names of God, the second writing the name of an idol in their place. Rabbi Levi says he did both. -/
namespace Talmud.AhabWroteOnTheDoorsOfSamaria
open Catalog

def paragraph17 : List String := ["(מלכים", "א", "טז,", "לג)", "ויעש", "אחאב", "את", "האשרה", "ויוסף", "אחאב", "לעשות", "להכעיס", "את", "ה'", "אלהי", "ישראל", "מכל", "מלכי", "ישראל", "אשר", "היו", "לפניו", "א\"ר", "יוחנן", "שכתב", "על", "דלתות", "שמרון", "אחאב", "כפר", "באלהי", "ישראל", "לפיכך", "אין", "לו", "חלק", "באלהי", "ישראל"]
def paragraph18 : List String := ["(דברי", "הימים", "ב", "כב,", "ט)", "ויבקש", "את", "אחזיהו", "וילכדהו", "והוא", "מתחבא", "בשמרון", "א\"ר", "לוי", "שהיה", "קודר", "אזכרות", "וכותב", "עבודת", "כוכבים", "תחתיהן"]

def words : List String := paragraph17 ++ paragraph18
abbrev noShare (denied wrote : Bool) : Bool := denied && wrote
abbrev replaced (excised wroteIdol : Bool) : Bool := excised && wroteIdol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  if p = «ahab» then decide ((words.drop 5).take 1 = ["אחאב"]) else
  if p = «rabbi-levi» then decide ((words.drop 51).take 1 = ["לוי"]) else
  if p = «ahaziah-(judah)» then decide ((words.drop 45).take 1 = ["אחזיהו"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ahab» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «ahaziah-(judah)» = true ∧
     (words.drop 28).take 10 = ["אחאב", "כפר", "באלהי", "ישראל", "לפיכך", "אין", "לו", "חלק", "באלהי", "ישראל"]) ∧
    (noShare d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ahab» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «ahaziah-(judah)» = true ∧
     (words.drop 52).take 7 = ["שהיה", "קודר", "אזכרות", "וכותב", "עבודת", "כוכבים", "תחתיהן"]) ∧
    (replaced e w = true ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.AhabWroteOnTheDoorsOfSamaria
