import VerifiedTalmud.Catalog
/-! 7b:15. Take the ensuing answer as a round trip measured in single traversals between two points. Endpoints agree after complete cycles and a nonempty trip requires at least two traversals. Rabbi Shimon ben Elazar’s analogy concerns repeated movement for its own procedural purpose. Compare two itineraries with identical endpoints. No effect on testimony is inferred by the arithmetic. -/
namespace Talmud.ASecondAscentToTheEasternGate
open Catalog

def words : List String := ["ואם", "אמרה", "טהורה", "אני", "מעלין", "אותה", "לשערי", "מזרח", "מעלין", "אותה"]
def context8ap1 : List String := ["התם", "קיימא", "דמסקינן", "לה", "ומחתינן", "לה", "כדי", "לייגעה", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "בית", "דין", "מסיעין", "את", "העדים", "ממקום", "למקום", "כדי", "שתטרף", "דעתן", "עליהן", "ויחזרו", "בהן"]


def traversals (cycles : Nat) := 2 * cycles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context8ap1.drop 9).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem sameEndpoint (n : Nat) :
    ((context8ap1.drop 2).take 6 = ["דמסקינן", "לה", "ומחתינן", "לה", "כדי", "לייגעה"] ∧
     (words.drop 4).take 4 = ["מעלין", "אותה", "לשערי", "מזרח"]) ∧
    ((0 < traversals n ↔ 2 ≤ traversals n) ∧ traversals n = n+n) := by
  refine ⟨by decide, ?_⟩
  unfold traversals
  omega

theorem repetition (a b : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (context8ap1.drop 2).take 6 = ["דמסקינן", "לה", "ומחתינן", "לה", "כדי", "לייגעה"] ∧
     (context8ap1.drop 14).take 7 = ["בית", "דין", "מסיעין", "את", "העדים", "ממקום", "למקום"] ∧
     (words.drop 8).take 2 = ["מעלין", "אותה"]) ∧
    (traversals a < traversals b ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold traversals
  omega

end Talmud.ASecondAscentToTheEasternGate
