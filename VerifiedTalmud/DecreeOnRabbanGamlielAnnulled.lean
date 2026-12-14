import VerifiedTalmud.Catalog
/-! 29a:14–15. The flag marks the death of one of those who issued the decree. It was issued when Turnus Rufus ploughed the Sanctuary. The death of one of those who decreed it; the officer who warned Rabban Gamliel fell from the roof. -/
namespace Talmud.DecreeOnRabbanGamlielAnnulled
open Catalog

def paragraph14 : List String := ["נחרשה", "העיר", "תניא", "כשחרב", "טורנוסרופוס", "הרשע", "את", "ההיכל", "נגזרה", "גזרה", "על", "רבן", "גמליאל", "להריגה", "בא", "אדון", "אחד", "ועמד", "בבית", "המדרש", "ואמר", "בעל", "החוטם", "מתבקש", "בעל", "החוטם", "מתבקש", "שמע", "רבן", "גמליאל", "אזל", "טשא", "מינייהו"]
def paragraph15 : List String := ["אזל", "לגביה", "בצנעא", "א\"ל", "אי", "מצילנא", "לך", "מייתית", "לי", "לעלמא", "דאתי", "א\"ל", "הן", "א\"ל", "אשתבע", "לי", "אשתבע", "ליה", "סליק", "לאיגרא", "נפיל", "ומית", "וגמירי", "דכי", "גזרי", "גזירתא", "ומית", "חד", "מינייהו", "מבטלי", "לגזרתייהו", "יצתה", "בת", "קול", "ואמרה", "אדון", "זה", "מזומן", "לחיי", "העולם", "הבא"]

def words : List String := paragraph14 ++ paragraph15
abbrev decreeStands (oneOfThemDied : Bool) := !oneOfThemDied

def inPassage (p : Person) : Bool :=
  if p = «turnus-rufus» then decide ((words.drop 4).take 1 = ["טורנוסרופוס"]) else
  if p = «rabban-gamliel» then decide ((words.drop 11).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «turnus-rufus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 8).take 6 = ["נגזרה", "גזרה", "על", "רבן", "גמליאל", "להריגה"]) ∧
    (decreeStands false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Bool) :
    (inPassage «turnus-rufus» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 59).take 5 = ["ומית", "חד", "מינייהו", "מבטלי", "לגזרתייהו"]) ∧
    (decreeStands d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DecreeOnRabbanGamlielAnnulled
