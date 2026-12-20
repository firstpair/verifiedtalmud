import VerifiedTalmud.Catalog
/-! 2b:10. Against the alternative of beautifying commandments, use Shmuel’s gesture of holding the hair in this case. The positive sense of the word and the gesture do different work. Under the local explanation of Rabbi Elazar HaKappar, isolate the concern about having to start again following impurity. The pure case does not activate that concern. -/
namespace Talmud.BeautyAndTheRiskOfRestarting
open Catalog

def words : List String := ["נזירא", "מילתא", "דעבירה", "ואמרי'", "ליה", "נאה"]
def context2bp9 : List String := ["אמר", "שמואל", "שתפוס", "בשערו", "ואמר", "אנאה"]
def context3ap1 : List String := ["אין", "דאפילו", "לרבי", "אלעזר", "הקפר", "דאמר", "נזיר", "חוטא", "הני", "מילי", "גבי", "נזיר", "טמא", "דאיידי", "דבעי", "מיסתר", "דאמ'", "רחמנא", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו", "כי", "טמא", "נזרו", "התם", "הוא", "דלמא", "אתי", "למיעבר", "על", "נזירותיה", "אבל", "נזיר", "טהור", "לאו", "חוטא", "קרי", "ביה:"]
def context2bp8 : List String := ["אהא", "נאה", "נזיר:", "ודלמא", "אנאה", "לפניו", "במצות", "כדתניא", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "אנאה", "לפניו", "במצות", "אעשה", "לפניו", "סוכה", "נאה", "לולב", "נאה", "ציצית", "נאה", "אכתוב", "לפניו", "ספר", "תורה", "נאה", "ואכרכנו", "בשיראין", "נאים"]


def objection (impure restart : Bool) := impure && restart
def readAsVow (hair indication : Bool) := hair && indication

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context2bp9.drop 0).take 4 = ["אמר", "שמואל", "שתפוס", "בשערו"]) else
  if p = «rabbi-elazar-hakappar» then decide ((context3ap1.drop 2).take 3 = ["לרבי", "אלעזר", "הקפר"]) else
  false

theorem ambiguous (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context2bp8.drop 4).take 3 = ["אנאה", "לפניו", "במצות"] ∧
     (words.drop 3).take 3 = ["ואמרי'", "ליה", "נאה"]) ∧
    (readAsVow h true ≠ readAsVow h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem restart (r : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (context3ap1.drop 34).take 7 = ["אבל", "נזיר", "טהור", "לאו", "חוטא", "קרי", "ביה:"] ∧
     (words.drop 0).take 3 = ["נזירא", "מילתא", "דעבירה"]) ∧
    (objection false r = false ∧ (objection true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BeautyAndTheRiskOfRestarting
