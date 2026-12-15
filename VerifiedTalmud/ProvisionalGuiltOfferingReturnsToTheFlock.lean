import VerifiedTalmud.Catalog
/-! 102a:17. The first flag marks uncertainty whether he sinned, the second that he learned he did not sin. The provisional offering is brought for an uncertain sin, so learning that he did not sin removes its basis. The first flag marks learning it before the slaughter, the second that he did not sin. Rabbi Meir rules that the ram goes out and grazes in the flock as non-sacred; the view of the Rabbis, cut off at the end of the paragraph, is not modeled. -/
namespace Talmud.ProvisionalGuiltOfferingReturnsToTheFlock
open Catalog

def words : List String := ["מיתיבי", "המביא", "אשם", "תלוי", "ונודע", "שלא", "חטא", "אם", "עד", "שלא", "נשחט", "נודע", "לו", "יצא", "וירעה", "בעדר", "דברי", "רבי", "מאיר", "וחכמים", "אומרים"]

abbrev provisionalNeeded (uncertain knownNotSinned : Bool) := uncertain && !knownNotSinned
abbrev grazesInFlock (knownBeforeSlaughter knownNotSinned : Bool) := knownBeforeSlaughter && knownNotSinned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["המביא", "אשם", "תלוי", "ונודע", "שלא", "חטא"]) ∧
    (provisionalNeeded true false = true ∧ provisionalNeeded true true = false ∧ provisionalNeeded false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (n b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 9 = ["אם", "עד", "שלא", "נשחט", "נודע", "לו", "יצא", "וירעה", "בעדר"]) ∧
    (grazesInFlock true true = true ∧ grazesInFlock false n = false ∧ grazesInFlock b false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.ProvisionalGuiltOfferingReturnsToTheFlock
