import VerifiedTalmud.Catalog
/-! 3b:10–12. Assume the other conditions of the thanksgiving offering. Count the loaves ready at slaughter. Restrict this comparison to improper time intent and an otherwise qualifying offering. Under the aligned explanation only intent at sprinkling blocks this route to liability for misuse. -/
namespace Talmud.TheCrustAndTheStageOfIntent
open Catalog

def paragraph10 : List String := ["שחטה", "עד", "שלא", "קרמו", "פניה", "בתנור", "ואפילו", "קרמו", "כולן", "חוץ", "מאחת", "מהן", "לא", "קדש", "הלחם", "שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"]
def paragraph11 : List String := ["אלמא", "פיגול", "מייתי", "לה", "לידי", "מעילה", "אישתיק"]
def paragraph12 : List String := ["כי", "אתא", "לקמיה", "דרבי", "אבא", "אמר", "ליה", "בזריקה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev bread (total crusted : Nat) := total = crusted
abbrev misuse (_atSlaughter atSprinkling : Bool) := !atSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 32).take 2 = ["דרבי", "אבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 9 = ["ואפילו", "קרמו", "כולן", "חוץ", "מאחת", "מהן", "לא", "קדש", "הלחם"]) ∧
    (¬ bread (n+1) n ∧ bread (n+1) (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold bread; omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 7 = ["שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"] ∧
     (words.drop 22).take 6 = ["אלמא", "פיגול", "מייתי", "לה", "לידי", "מעילה"] ∧
     (words.drop 34).take 3 = ["אמר", "ליה", "בזריקה"]) ∧
    (misuse s false = true ∧ misuse s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheCrustAndTheStageOfIntent
