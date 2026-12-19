import VerifiedTalmud.Catalog
/-! 81b:6. Model possession of some land in each named terrain without assuming equal areas. Any qualifying share includes both upland and valley. The passage extends the pattern to earlier neighbors. Missing even the lowland suffices to contradict that pattern. -/
namespace Talmud.TribalTerrainClause
open Catalog

def words : List String := ["ואין", "לך", "כל", "שבט", "ושבט", "מישראל", "שאין", "לו", "בהר", "ובשפלה", "ובנגב", "ובעמק", "שנאמר", "(דברים", "א,", "ז)", "פנו", "וסעו", "לכם", "ובאו", "הר", "האמורי", "ואל", "כל", "שכניו", "בערבה", "בהר", "בשפלה", "ובנגב", "ובחוף", "הים", "וגו'", "וכן", "אתה", "מוצא", "בכנענים", "ובפריזים", "ובאמוריים", "שלפניהם", "שנאמר", "ואל", "כל", "שכניו", "אלמא", "שכניו", "הכי", "הוו:"]

structure Portion where
  mountain : Prop
  lowland : Prop
  negev : Prop
  valley : Prop
def representsAll (p : Portion) := p.mountain ∧ p.lowland ∧ p.negev ∧ p.valley

theorem textualCase (p : Portion) :
    ((words.drop 0).take 12 = ["ואין", "לך", "כל", "שבט", "ושבט", "מישראל", "שאין", "לו", "בהר", "ובשפלה", "ובנגב", "ובעמק"]) ∧
    (representsAll p → p.mountain ∧ p.valley) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨h.1,h.2.2.2⟩

theorem consequence (p : Portion) :
    ((words.drop 32).take 7 = ["וכן", "אתה", "מוצא", "בכנענים", "ובפריזים", "ובאמוריים", "שלפניהם"]) ∧
    (¬p.lowland → ¬representsAll p) := by
  refine ⟨by decide, ?_⟩
  intro absent h
  exact absent h.2.1

end Talmud.TribalTerrainClause
