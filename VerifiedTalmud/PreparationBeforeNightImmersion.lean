import VerifiedTalmud.Catalog
/-! 68a:5–6. The first field allows washing shortly before nightfall when circumstances permit. Immersion remains at night. The second field requires preparation at night when timely daytime washing is unavailable, as after Shabbat. -/
namespace Talmud.PreparationBeforeNightImmersion
open Catalog

def paragraph5 : List String := ["והלכתא", "אשה", "חופפת", "ביום", "וטובלת", "בלילה", "והלכתא", "אשה", "לא", "תחוף", "אלא", "בלילה", "(אלא)", "קשיא", "הלכתא", "אהלכתא"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "דאפשר", "הא", "דלא", "אפשר"]

def words : List String := paragraph5 ++ paragraph6
abbrev schedule252 (dayPossible : Bool) := (dayPossible, !dayPossible)

theorem textualCase (p : Bool) :
    ((words.drop 1).take 5 = ["אשה", "חופפת", "ביום", "וטובלת", "בלילה"] ∧
     (words.drop 18).take 2 = ["הא", "דאפשר"]) ∧
    ((schedule252 p).1 = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 7).take 5 = ["אשה", "לא", "תחוף", "אלא", "בלילה"] ∧
     (words.drop 16).take 7 = ["לא", "קשיא", "הא", "דאפשר", "הא", "דלא", "אפשר"]) ∧
    ((schedule252 p).2 = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PreparationBeforeNightImmersion
