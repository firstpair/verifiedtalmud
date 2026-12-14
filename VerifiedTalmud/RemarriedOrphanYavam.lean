import VerifiedTalmud.Catalog
/-! 109a:1. A true flag marks a minor whom her father gave in marriage and who was divorced in his lifetime. A false flag marks the orphan of the earlier clause. The mishnah’s Rabbi Elazar forbids in both cases. He is left unnamed because the reading of the name is not settled here. -/
namespace Talmud.RemarriedOrphanYavam
open Catalog

def words : List String := ["ורבי", "אלעזר", "אוסר", "וכן", "המגרש", "את", "היתומה", "והחזירה", "מותרת", "ליבם", "ורבי", "אלעזר", "אוסר", "קטנה", "שהשיאה", "אביה", "ונתגרשה", "כיתומה", "בחיי", "האב", "והחזירה", "דברי", "הכל", "אסורה", "ליבם:"]

abbrev firstView (byFather : Bool) := !byFather
abbrev elazarView (_byFather : Bool) := false

theorem textualCase (b : Bool) :
    ((words.drop 4).take 6 = ["המגרש", "את", "היתומה", "והחזירה", "מותרת", "ליבם"]) ∧
    (firstView b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 4 = ["דברי", "הכל", "אסורה", "ליבם:"]) ∧
    (firstView b = elazarView b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RemarriedOrphanYavam
