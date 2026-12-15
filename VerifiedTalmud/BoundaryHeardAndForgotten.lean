import VerifiedTalmud.Catalog
/-! 70b:13. The first flag marks that he heard a limit, the second that he remembered it. He heard one and forgot it. The first flag marks its descent to the rough valley, the second the breaking of its neck. Its descent to the valley already forbids it. -/
namespace Talmud.BoundaryHeardAndForgotten
open Catalog

def words : List String := ["מכלל", "דמחיים", "אסורה", "אין", "אמר", "רבי", "ינאי", "גבול", "שמעתי", "ושכחתי", "ונסבין", "חברייא", "למימר", "ירידתה", "לנחל", "איתן", "היא", "אוסרתה:"]

abbrev knownLimit (heard remembered : Bool) : Bool := heard && remembered
abbrev forbiddenHeifer (descended neckBroken : Bool) : Bool := descended || neckBroken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 3 = ["גבול", "שמעתי", "ושכחתי"]) ∧
    (knownLimit true false = false ∧ knownLimit h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 13).take 4 = ["ירידתה", "לנחל", "איתן", "היא"]) ∧
    (forbiddenHeifer true n = true ∧ forbiddenHeifer false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BoundaryHeardAndForgotten
