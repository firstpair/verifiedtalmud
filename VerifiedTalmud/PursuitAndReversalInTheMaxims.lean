import VerifiedTalmud.Catalog
/-! 13b:13. Compare the two maxims as paired alternatives. The inputs record self-exaltation and active pursuit independently. Under matched choices the moment presses the person who forces it, whereas greatness seeks the one who flees it. -/
namespace Talmud.PursuitAndReversalInTheMaxims
open Catalog

def words : List String := ["ללמדך", "שכל", "המשפיל", "עצמו", "הקב\"ה", "מגביהו", "וכל", "המגביה", "עצמו", "הקב\"ה", "משפילו", "כל", "המחזר", "על", "הגדולה", "גדולה", "בורחת", "ממנו", "וכל", "הבורח", "מן", "הגדולה", "גדולה", "מחזרת", "אחריו", "וכל", "הדוחק", "את", "השעה", "שעה", "דוחקתו", "וכל", "הנדחה", "מפני", "שעה", "שעה", "עומדת", "לו"]

abbrev raised (selfExalts : Bool) := !selfExalts
abbrev greatnessSeeks (pursues : Bool) := !pursues
abbrev momentPresses (forces : Bool) := forces

theorem textualCase (e p : Bool) :
    ((words.drop 1).take 10 = ["שכל", "המשפיל", "עצמו", "הקב\"ה", "מגביהו", "וכל", "המגביה", "עצמו", "הקב\"ה", "משפילו"] ∧
     (words.drop 11).take 14 = ["כל", "המחזר", "על", "הגדולה", "גדולה", "בורחת", "ממנו", "וכל", "הבורח", "מן", "הגדולה", "גדולה", "מחזרת", "אחריו"]) ∧
    (raised e = greatnessSeeks p ↔ e = p) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 13 = ["וכל", "הדוחק", "את", "השעה", "שעה", "דוחקתו", "וכל", "הנדחה", "מפני", "שעה", "שעה", "עומדת", "לו"]) ∧
    (momentPresses a ≠ greatnessSeeks a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PursuitAndReversalInTheMaxims
