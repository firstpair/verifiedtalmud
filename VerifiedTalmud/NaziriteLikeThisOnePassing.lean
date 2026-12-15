import VerifiedTalmud.Catalog
/-! 3a:1–2. First flag: the nazirite became impure; second: Rabbi Elazar HaKappar’s view. Only an impure nazirite, who may come to break his vow, is called a sinner. First flag: he said “I am like this”; second: a nazirite was passing before him. Shmuel says the vow takes effect when a nazirite was passing. -/
namespace Talmud.NaziriteLikeThisOnePassing
open Catalog

def paragraph1 : List String := ["אין", "דאפילו", "לרבי", "אלעזר", "הקפר", "דאמר", "נזיר", "חוטא", "הני", "מילי", "גבי", "נזיר", "טמא", "דאיידי", "דבעי", "מיסתר", "דאמ'", "רחמנא", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו", "כי", "טמא", "נזרו", "התם", "הוא", "דלמא", "אתי", "למיעבר", "על", "נזירותיה", "אבל", "נזיר", "טהור", "לאו", "חוטא", "קרי", "ביה:"]
def paragraph2 : List String := ["הריני", "כזה:", "נהי", "נמי", "דתפוס", "בשערו", "הריני", "כזה", "לא", "אמר", "אמר", "שמואל", "כגון", "שהיה", "נזיר", "עובר", "לפניו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev sinner (impure hakapparView : Bool) : Bool := impure && hakapparView
abbrev vowTakes (saidLikeThis naziritePassing : Bool) : Bool := saidLikeThis && naziritePassing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 2).take 3 = ["לרבי", "אלעזר", "הקפר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["הני", "מילי", "גבי", "נזיר", "טמא"]) ∧
    (sinner true true = true ∧ sinner false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 53).take 5 = ["כגון", "שהיה", "נזיר", "עובר", "לפניו:"]) ∧
    (vowTakes true true = true ∧ vowTakes s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteLikeThisOnePassing
