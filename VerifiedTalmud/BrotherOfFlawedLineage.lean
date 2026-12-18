import VerifiedTalmud.Catalog
/-! 22b:2–4. A priest becomes impure for him. The flags say brother and flawed lineage. It does not. -/
namespace Talmud.BrotherOfFlawedLineage
open Catalog

def paragraph2 : List String := ["ואחיו", "הוא", "לכל", "דבר:", "למאי", "הלכתא", "ליורשו", "וליטמא", "לו"]
def paragraph3 : List String := ["פשיטא", "אחיו", "הוא", "סד\"א", "הואיל", "וכתיב", "(ויקרא", "כא,", "ב)", "כי", "אם", "לשארו", "הקרוב", "אליו", "ואמר", "מר", "שארו", "זו", "אשתו", "וכתיב", "(ויקרא", "כא,", "ד)", "לא", "יטמא", "בעל", "בעמיו", "להחלו", "יש", "בעל", "שמטמא", "ויש", "בעל", "שאין", "מטמא", "הא", "כיצד", "מטמא", "הוא", "לאשתו", "כשרה", "ואין", "מטמא", "לאשתו", "פסולה"]
def paragraph4 : List String := ["ה\"נ", "מטמא", "הוא", "לאח", "כשר", "ואין", "מטמא", "לאח", "פסול", "קמ\"ל", "ואימא", "ה\"נ", "התם", "לאפוקי", "קיימא", "הכא", "אחיו", "הוא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev impureFor2292 (brother : Bool) (_flawed : Bool) := brother

theorem textualCase  :
    ((words.drop 6).take 3 = ["ליורשו", "וליטמא", "לו"]) ∧
    (impureFor2292 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 69).take 3 = ["הכא", "אחיו", "הוא:"]) ∧
    (impureFor2292 true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BrotherOfFlawedLineage
