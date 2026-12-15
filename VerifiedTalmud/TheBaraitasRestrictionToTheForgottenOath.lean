import VerifiedTalmud.Catalog
/-! 26a:19. Fix the breach of the oath and distinguish the two single causes of unawareness. Simultaneous lapses are outside this model. The suggested expansion would admit both isolated lapses. Characterize exactly the case rejected from that pair. -/
namespace Talmud.TheBaraitasRestrictionToTheForgottenOath
open Catalog

def words : List String := ["ונעלם", "ממנו", "שנתעלם", "ממנו", "שבועה", "יכול", "שנתעלם", "ממנו", "חפץ", "תלמוד", "לומר", "בשבועה", "ונעלם", "ממנו", "על", "העלם", "שבועה", "הוא", "חייב", "ואינו", "חייב", "על", "העלם", "חפץ:"]

inductive Lapse where | oath | object deriving DecidableEq
abbrev liable (l : Lapse) := l = .oath

theorem textualCase  :
    ((words.drop 14).take 10 = ["על", "העלם", "שבועה", "הוא", "חייב", "ואינו", "חייב", "על", "העלם", "חפץ:"]) ∧
    (liable .oath ∧ ¬ liable .object) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Lapse) :
    ((words.drop 5).take 4 = ["יכול", "שנתעלם", "ממנו", "חפץ"] ∧
     (words.drop 9).take 5 = ["תלמוד", "לומר", "בשבועה", "ונעלם", "ממנו"]) ∧
    (¬ liable l ↔ l = .object) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheBaraitasRestrictionToTheForgottenOath
