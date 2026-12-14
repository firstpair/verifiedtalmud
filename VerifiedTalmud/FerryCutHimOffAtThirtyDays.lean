import VerifiedTalmud.Catalog
/-! 3a:9–11. He reached the river at the end of thirty days and the ferry kept him back; Shmuel ruled that this is not called coming, so the divorce took effect. The flags mark duress and a common, foreseeable duress. Common duress differs: he should have stipulated for it and did not. Rare duress may still excuse. -/
namespace Talmud.FerryCutHimOffAtThirtyDays
open Catalog

def paragraph9 : List String := ["ת\"ש", "מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "הרי", "זה", "גט", "מאי", "לאו", "הוא", "הדין", "לחלה", "לא", "מת", "דוקא", "דלא", "ניחא", "ליה", "דתפול", "קמי", "יבם"]
def paragraph10 : List String := ["ת\"ש", "מההוא", "דאמר", "להו", "אי", "לא", "אתינא", "מכאן", "ועד", "שלשים", "יום", "ליהוי", "גיטא", "אתא", "בסוף", "תלתין", "יומין", "ופסקיה", "מברא", "ואמר", "להו", "חזו", "דאתאי", "חזו", "דאתאי", "ואמר", "שמואל", "לא", "שמיה", "מתיא"]
def paragraph11 : List String := ["אונסא", "דשכיח", "שאני", "דכיון", "דאיבעי", "ליה", "לאתנויי", "ולא", "אתני", "איהו", "הוא", "דאפסיד", "אנפשיה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev excused (duress common : Bool) := duress && !common

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 58).take 1 = ["שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 57).take 5 = ["ואמר", "שמואל", "לא", "שמיה", "מתיא"]) ∧
    (excused d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 66).take 5 = ["דאיבעי", "ליה", "לאתנויי", "ולא", "אתני"]) ∧
    (excused true false = true ∧ excused false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FerryCutHimOffAtThirtyDays
