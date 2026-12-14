import VerifiedTalmud.Catalog
/-! 9a:20–23. The three flags mark inadvertent, deliberate and compelled impurity. Another baraita reads pitom as deliberate; the conclusion is that all three bring the offering. The first flag marks that pitom is written and the second that peta is. With pitom alone one would limit the offering to inadvertence as elsewhere; peta, meaning inadvertent, shows that pitom covers compulsion and intent. -/
namespace Talmud.SuddenlyAndInAnInstant
open Catalog

def paragraph20 : List String := ["תניא", "אידך", "פתאום", "זה", "מזיד", "וכן", "הוא", "אומר", "(משלי", "כב,", "ג)", "ערום", "ראה", "רעה", "ונסתר", "ופתאים", "עברו", "ונענשו"]
def paragraph21 : List String := ["נכתוב", "קרא", "פתאום", "דמשמע", "שוגג", "ומשמע", "מזיד", "ומשמע", "אונס", "מזיד", "ואונס", "כדאמר", "ומשמע", "נמי", "שוגג", "דכתיב", "(משלי", "יד,", "טו)", "פתי", "יאמין", "לכל", "דבר", "ולא", "נכתוב", "קרא", "פתע"]
def paragraph22 : List String := ["אי", "כתב", "קרא", "פתאום", "דמשמע", "שוגג", "ומשמע", "מזיד", "ומשמע", "אונס", "ה\"א", "כי", "מייתי", "קרבן", "בשוגג", "מידי", "דהוי", "אתורה", "כולה", "אבל", "אונס", "ומזיד", "אימא", "לא"]
def paragraph23 : List String := ["כתב", "רחמנא", "פתע", "דשוגג", "הוא", "לגלויי", "עליה", "דפתאום", "דאונס", "ומזיד", "הוא", "דאפי'", "הכי", "חייב", "רחמנא:"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev nazirLiable (inadvertent deliberate compelled : Bool) := inadvertent || deliberate || compelled
abbrev coversDeliberate (pitomWritten petaWritten : Bool) := pitomWritten && petaWritten

theorem textualCase (i d : Bool) :
    ((words.drop 2).take 3 = ["פתאום", "זה", "מזיד"]) ∧
    (nazirLiable false true false = true ∧ nazirLiable i d true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 69).take 5 = ["כתב", "רחמנא", "פתע", "דשוגג", "הוא"]) ∧
    (coversDeliberate true p = p ∧ coversDeliberate false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SuddenlyAndInAnInstant
