import VerifiedTalmud.Catalog
/-! 25a:14. Track only the stated restriction on sacred speech. The passage does not distinguish the numbered namesakes of Rav Hamnuna. Opposite refers to facing the stream. No conclusion is drawn about further rabbinic restrictions. -/
namespace Talmud.HamnunasLimitOnTheScripturalRestriction
open Catalog

def words : List String := ["סבר", "לה", "כי", "הא", "דרב", "המנונא", "דאמר", "רב", "המנונא", "לא", "אסרה", "תורה", "אלא", "כנגד", "עמוד", "בלבד"]

abbrev scriptural (flowing opposite : Bool) := flowing && opposite

theorem textualCase (o : Bool) :
    ((words.drop 6).take 10 = ["דאמר", "רב", "המנונא", "לא", "אסרה", "תורה", "אלא", "כנגד", "עמוד", "בלבד"]) ∧
    (scriptural true o ≠ scriptural false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    ((words.drop 9).take 7 = ["לא", "אסרה", "תורה", "אלא", "כנגד", "עמוד", "בלבד"]) ∧
    (scriptural f true ≠ scriptural f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HamnunasLimitOnTheScripturalRestriction
