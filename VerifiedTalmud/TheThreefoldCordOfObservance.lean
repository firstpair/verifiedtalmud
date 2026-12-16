import VerifiedTalmud.Catalog
/-! 43b:12. Rabbi Eliezer ben Yaakov counts the two placements of tefillin together, with tzitzit and mezuza as the other strands. Even with fringes and mezuza, one placement leaves only two complete groups. The image expresses reinforcement rather than guaranteed conduct. -/
namespace Talmud.TheThreefoldCordOfObservance
open Catalog

def words : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "כל", "שיש", "לו", "תפילין", "בראשו", "ותפילין", "בזרועו", "וציצית", "בבגדו", "ומזוזה", "בפתחו", "הכל", "בחיזוק", "שלא", "יחטא", "שנאמר", "(קהלת", "ד,", "יב)", "והחוט", "המשולש", "לא", "במהרה", "ינתק", "ואומר", "(תהלים", "לד,", "ח)", "חונה", "מלאך", "ה'", "סביב", "ליראיו", "ויחלצם"]

abbrev cord217 (head arm fringe door : Bool) := (head && arm).toNat + fringe.toNat + door.toNat

theorem textualCase (h a f d : Bool) :
    ((words.drop 8).take 8 = ["תפילין", "בראשו", "ותפילין", "בזרועו", "וציצית", "בבגדו", "ומזוזה", "בפתחו"]) ∧
    (cord217 h a f d = 3 ↔ h = true ∧ a = true ∧ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> cases f <;> cases d <;> decide

theorem consequence (h : Bool) :
    ((words.drop 16).take 4 = ["הכל", "בחיזוק", "שלא", "יחטא"] ∧
     (words.drop 24).take 5 = ["והחוט", "המשולש", "לא", "במהרה", "ינתק"]) ∧
    (cord217 h (!h) true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheThreefoldCordOfObservance
