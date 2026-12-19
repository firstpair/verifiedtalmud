import VerifiedTalmud.Catalog
/-! 64a:8–10. In Rami bar Ḥama’s sequence the earlier pair differs by volume threshold. Even when thresholds coincide, two separate specimens leave open whether to treat the lower one as a support. Test when respecting the separation changes the result. Assume fixed separate layers. Record the possible floating reading in the three comparisons, dissolved carcass, the next bodily fluid and purification water. Each depends on its classification as a support. No classification is selected. -/
namespace Talmud.FloatingImpurityAndSupports
open Catalog

def paragraph8 : List String := ["שרץ", "על", "גבי", "שרץ", "מהו", "הני", "ודאי", "חד", "שיעורא", "נינהו", "או", "דילמא", "כיון", "דמפסקי", "מהדדי", "לא"]
def paragraph9 : List String := ["ואת\"ל", "שרץ", "על", "גבי", "שרץ", "כיון", "דמפסקי", "מהדדי", "כמאן", "דמנחא", "בכלי", "דמי", "שרץ", "על", "גבי", "נבלה", "שנימוחה", "מהו", "כיון", "דנימוחה", "הויא", "ליה", "משקה", "או", "דלמא", "האי", "אוכלא", "הוא"]
def paragraph10 : List String := ["ואת\"ל", "דאוכלא", "הוא", "שרץ", "ע\"ג", "שכבת", "זרע", "מהו", "ואת\"ל", "כיון", "דמיתעקרא", "ה\"ל", "כי", "אוכלא", "שרץ", "ע\"ג", "מי", "חטאת", "ומי", "חטאת", "צפין", "על", "גבי", "המים", "מהו", "לא", "ידעינן", "תיקו:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context64ap5 : List String := ["בעי", "רמי", "בר", "חמא", "מת", "בכלי", "וכלי", "צף", "על", "פני", "המים", "מהו", "בתר", "כלי", "אזלינן", "או", "בתר", "מיתא", "אזלינן"]
def context64ap7 : List String := ["ואת\"ל", "כמאן", "דמחתא", "טומאה", "בכלי", "דמיא", "וטמא", "ודאי", "שרץ", "על", "גבי", "נבלה", "ונבלה", "צפה", "מהו", "כיון", "דתרוייהו", "טומאת", "ערב", "אינון", "טומאה", "סמיכתא", "היא", "או", "דילמא", "האי", "כזית", "והאי", "כעדשה"]
def joined (sameMeasure separated respectSeparation : Bool) :=
  sameMeasure && !(separated && respectSeparation)
def floating (solid1 solid2 solid3 : Bool) :=
  [!solid1, !solid2, !solid3]
def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context64ap5.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 4 = ["שרץ", "על", "גבי", "שרץ"] ∧
     (words.drop 7).take 3 = ["חד", "שיעורא", "נינהו"] ∧
     (words.drop 12).take 4 = ["כיון", "דמפסקי", "מהדדי", "לא"]) ∧
    (((context64ap7.drop 25).take 4 = ["האי", "כזית", "והאי", "כעדשה"]) ∧ (joined m d true ≠ joined m d false ↔ m = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 28).take 5 = ["שרץ", "על", "גבי", "נבלה", "שנימוחה"] ∧
     (words.drop 36).take 3 = ["הויא", "ליה", "משקה"] ∧
     (words.drop 48).take 3 = ["ע\"ג", "שכבת", "זרע"] ∧
     (words.drop 59).take 3 = ["ע\"ג", "מי", "חטאת"] ∧
     (words.drop 69).take 3 = ["לא", "ידעינן", "תיקו:"]) ∧
    (floating a b c = [true,true,true] ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.FloatingImpurityAndSupports
