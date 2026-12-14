import VerifiedTalmud.Catalog
/-! 103b:15. The second flag is false on his view: the blood does not effect acceptance for the hide by itself. The third marks a hide flayed before the sprinkling. If the blood did serve the hide by itself, a hide flayed first would go to the priests even when the altar did not acquire the flesh. The Gemara assigns the unqualified mishna to Rabbi Elazar son of Rabbi Shimon for this reason. -/
namespace Talmud.HideFlayedBeforeSprinkling
open Catalog

def words : List String := ["גמ׳", "כל", "שלא", "זכה", "המזבח", "בבשרה", "לא", "זכו", "הכהנים", "בעורה", "ואע\"ג", "דאפשטיה", "לעור", "קודם", "זריקה", "מני", "רבי", "אלעזר", "ברבי", "שמעון", "היא", "דאמר", "אין", "הדם", "מרצה", "על", "העור", "בפני", "עצמו"]

abbrev hideToPriests (altarAcquiredFlesh bloodServesHideAlone flayedFirst : Bool) := altarAcquiredFlesh || (flayedFirst && bloodServesHideAlone)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 16).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (a f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 22).take 7 = ["אין", "הדם", "מרצה", "על", "העור", "בפני", "עצמו"]) ∧
    (hideToPriests a false f = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 1).take 9 = ["כל", "שלא", "זכה", "המזבח", "בבשרה", "לא", "זכו", "הכהנים", "בעורה"]) ∧
    (hideToPriests false true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HideFlayedBeforeSprinkling
