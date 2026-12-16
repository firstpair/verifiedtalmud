import VerifiedTalmud.Catalog
/-! 89b:14. The question concerns a reported first betrothal. Absence of a definite finding leaves both factual possibilities open. A confirmed negative excludes the positive possibility. The question itself supplies no ruling on how to proceed. -/
namespace Talmud.TheUnresolvedFirstBetrothal
open Catalog

def words : List String := ["לא", "מצאו", "דבר", "על", "בוריו", "מהו"]

abbrev possible621 (evidence : Option Bool) (betrothed : Bool) := evidence = none ∨ evidence = some betrothed

theorem textualCase (b : Bool) :
    ((words.drop 0).take 6 = ["לא", "מצאו", "דבר", "על", "בוריו", "מהו"]) ∧
    (possible621 none b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 0).take 6 = ["לא", "מצאו", "דבר", "על", "בוריו", "מהו"]) ∧
    (possible621 (some false) b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheUnresolvedFirstBetrothal
