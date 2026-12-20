import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoWaysOutAndTheOpeningVerb
/-! 14a:3, 14a:6. Rav Shmuel bar Yehuda’s teaching puts a second demand on the word Israel. With one occurrence allocated to the court, at least one remains for the release exactly from two occurrences onward. Use the earlier table of exits. Both bonds have a living route to release, though only one uses a bill of divorce. Rav Ashi also answers the objection about who creates and releases the bond. -/
namespace Talmud.DeathAndHalitzaCompared
open Catalog

def paragraph3 : List String := ["בחליצה:", "מנלן", "דכתיב", "(דברים", "כה,", "י)", "ונקרא", "שמו", "בישראל", "בית", "חלוץ", "הנעל", "כיון", "שחלץ", "בה", "נעל", "הותרה", "לכל", "ישראל"]
def paragraph6 : List String := ["ובמיתת", "היבם:", "מנלן", "ק\"ו", "ומה", "אשת", "איש", "שהיא", "בחנק", "מיתת", "הבעל", "מתירתה", "יבמה", "שהיא", "בלאו", "לא", "כל", "שכן"]
def context14ap4 : List String := ["האי", "ישראל", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתני", "רב", "שמואל", "בר", "יהודה", "בישראל", "בב\"ד", "של", "ישראל", "ולא", "בבית", "דין", "של", "עובדי", "כוכבים", "תרי", "בישראל", "כתיבי"]
def context14ap8 : List String := ["אלא", "מה", "לאשת", "איש", "שכן", "אוסרה", "מתירה", "אמר", "רב", "אשי", "הא", "נמי", "אוסרה", "מתירה", "יבם", "אוסרה", "יבם", "שרי", "לה"]
def context14ap7 : List String := ["מה", "לאשת", "איש", "שכן", "יוצאה", "בגט", "תאמר", "בזו", "שאינה", "יוצאה", "בגט", "הא", "נמי", "יוצאה", "בחליצה"]
def words : List String := paragraph3 ++ paragraph6

open TwoWaysOutAndTheOpeningVerb
def alternative (levir : Bool) := exits levir ExitMode.bill || exits levir ExitMode.release

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((context14ap4.drop 9).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  if p = «rav-ashi» then decide ((context14ap8.drop 7).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem twoUses (n : Nat) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (context14ap4.drop 23).take 3 = ["תרי", "בישראל", "כתיבי"] ∧
     (words.drop 6).take 6 = ["ונקרא", "שמו", "בישראל", "בית", "חלוץ", "הנעל"] ∧
     (words.drop 12).take 7 = ["כיון", "שחלץ", "בה", "נעל", "הותרה", "לכל", "ישראל"]) ∧
    ((1 ≤ n - 1 ↔ 2 ≤ n) ∧ 2 - 1 = (1 : Nat)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem comparison (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context14ap7.drop 11).take 4 = ["הא", "נמי", "יוצאה", "בחליצה"] ∧
     (context14ap8.drop 14).take 5 = ["יבם", "אוסרה", "יבם", "שרי", "לה"] ∧
     (words.drop 23).take 8 = ["ומה", "אשת", "איש", "שהיא", "בחנק", "מיתת", "הבעל", "מתירתה"] ∧
     (words.drop 31).take 6 = ["יבמה", "שהיא", "בלאו", "לא", "כל", "שכן"]) ∧
    (alternative l = true ∧ exits l ExitMode.death = true ∧ exits l ExitMode.bill ≠ exits l ExitMode.release) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DeathAndHalitzaCompared
