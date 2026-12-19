import VerifiedTalmud.Catalog
/-! 22b:17–22. The initial argument is reversible. Under the two-sided criterion in the reply a corresponding free term on the other side is also required for agreement against objections. The redundant reference concerns land creatures. Thus formation has two available terms, while creation of the sea creatures has only the human-side term. The practical criterion follows in paragraph 23. -/
namespace Talmud.FormationAndCreationFreeTerms
open Catalog

def paragraph17 : List String := ["ועוד", "נגמר", "בריאה", "מבריאה", "דכתיב", "(בראשית", "א:כז)", "ויברא", "אלהים", "את", "האדם", "בצלמו"]
def paragraph18 : List String := ["אמרי", "ויברא", "לגופיה", "וייצר", "לאפנויי", "ודנין", "יצירה", "מיצירה"]
def paragraph19 : List String := ["אדרבה", "וייצר", "לגופיה", "ויברא", "לאפנויי", "ודנין", "בריאה", "מבריאה"]
def paragraph20 : List String := ["אלא", "וייצר", "מופנה", "משני", "צדדין", "מופנה", "גבי", "אדם", "ומופנה", "גבי", "בהמה", "ויברא", "גבי", "אדם", "מופנה", "גבי", "תנינים", "אינו", "מופנה"]
def paragraph21 : List String := ["מאי", "מופנה", "גבי", "בהמה", "אילימא", "מדכתיב", "(בראשית", "א:כה)", "ויעש", "אלהים", "את", "חית", "הארץ", "וכתיב", "(בראשית", "ב", ")", "ויצר", "[ה']", "אלהים", "מן", "האדמה", "כל", "חית", "השדה", "גבי", "תנין", "נמי", "אפנויי", "מופנה", "דכתיב", "(בראשית", "א:כה)", "ואת", "כל", "רמש", "האדמה", "וכתיב", "(בראשית", "א:כא)", "ויברא", "אלהים", "את", "התנינים", "הגדולים"]
def paragraph22 : List String := ["רמש", "דכתיב", "התם", "דיבשה", "הוא", "ומאי", "נפקא", "מינה", "בין", "מופנה", "מצד", "אחד", "למופנה", "משני", "צדדין"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context22bp23 : List String := ["נפקא", "מינה", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "כל", "גזרה", "שוה", "שאינה", "מופנה", "כל", "עיקר", "אין", "למדין", "הימנה", "מופנה", "מצד", "אחד", "לרבי", "ישמעאל", "למדין", "ואין", "מושיבין", "לרבנן", "למדין", "ומשיבין", "מופנה", "משני", "צדדין", "דברי", "הכל", "למדין", "ואין", "משיבין"]
def freeSides (human counterpart : Bool) := human.toNat + counterpart.toNat
def unopposedByAll (n : Nat) := decide (n = 2)

theorem textualCase (other : Bool) :
    ((words.drop 1).take 3 = ["נגמר", "בריאה", "מבריאה"] ∧
     (words.drop 13).take 4 = ["ויברא", "לגופיה", "וייצר", "לאפנויי"] ∧
     (words.drop 20).take 5 = ["אדרבה", "וייצר", "לגופיה", "ויברא", "לאפנויי"] ∧
     (words.drop 29).take 4 = ["וייצר", "מופנה", "משני", "צדדין"]) ∧
    ((context22bp23.drop 31).take 8 = ["מופנה", "משני", "צדדין", "דברי", "הכל", "למדין", "ואין", "משיבין"] ∧ (unopposedByAll (freeSides true other) = true ↔ other = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence  :
    ((words.drop 43).take 4 = ["גבי", "תנינים", "אינו", "מופנה"] ∧
     (words.drop 87).take 5 = ["ויברא", "אלהים", "את", "התנינים", "הגדולים"] ∧
     (words.drop 92).take 5 = ["רמש", "דכתיב", "התם", "דיבשה", "הוא"] ∧
     (words.drop 100).take 7 = ["בין", "מופנה", "מצד", "אחד", "למופנה", "משני", "צדדין"]) ∧
    ((context22bp23.drop 31).take 8 = ["מופנה", "משני", "צדדין", "דברי", "הכל", "למדין", "ואין", "משיבין"] ∧ (freeSides true true = 2 ∧ freeSides true false = 1 ∧ unopposedByAll 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FormationAndCreationFreeTerms
