import VerifiedTalmud.Catalog
/-! 9b:14. A true flag marks adultery that forbids a wife to her husband. Theft and robbery share the false flag because restitution is possible. The teaching sets the one case against the other two. -/
namespace Talmud.IrreparableWrong
open Catalog

def words : List String := ["והא", "תניא", "רבי", "שמעון", "בן", "מנסיא", "אומר", "גונב", "אדם", "אפשר", "שיחזיר", "גנבו", "ויתקן", "גוזל", "אדם", "אפשר", "שיחזיר", "גזלו", "ויתקן", "אבל", "הבא", "על", "אשת", "איש", "ואסרה", "לבעלה", "נטרד", "מן", "העולם", "והלך", "לו"]

abbrev fixable (adultery : Bool) := !adultery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 7).take 6 = ["גונב", "אדם", "אפשר", "שיחזיר", "גנבו", "ויתקן"]) ∧
    (fixable a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 26).take 5 = ["נטרד", "מן", "העולם", "והלך", "לו"]) ∧
    (fixable a ≠ fixable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IrreparableWrong
