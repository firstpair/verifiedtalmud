import VerifiedTalmud.Catalog
/-! 17b:13. Represent rain by whole units and assume the losses do not exceed the original amount. Model the alternative by reducing waste through timing or placement. The arithmetic gives a possibility, leaving the broader question open. -/
namespace Talmud.AddingRainOrChangingItsUse
open Catalog

def words : List String := ["לטובה", "מיהא", "ליקרעיה", "לגזר", "דינייהו", "ולוסיף", "להו", "שאני", "התם", "דאפשר", "בהכי"]

abbrev useful (total lost : Nat) := total - lost

theorem textualCase (lost total extra : Nat) :
    ((words.drop 0).take 7 = ["לטובה", "מיהא", "ליקרעיה", "לגזר", "דינייהו", "ולוסיף", "להו"]) ∧
    (lost ≤ total → useful (total + extra) lost = useful total lost + extra) := by
  refine ⟨by decide, ?_⟩
  unfold useful; omega

theorem consequence (small large total : Nat) :
    ((words.drop 7).take 4 = ["שאני", "התם", "דאפשר", "בהכי"]) ∧
    (small < large → large ≤ total → useful total large < useful total small) := by
  refine ⟨by decide, ?_⟩
  unfold useful; omega

end Talmud.AddingRainOrChangingItsUse
