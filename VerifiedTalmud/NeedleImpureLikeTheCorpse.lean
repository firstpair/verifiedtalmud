import VerifiedTalmud.Catalog
/-! 19b:11. The flags mark a metal object and its contact with a corpse. “A sword is like the corpse”, so such a needle has the corpse’s status. It would render both people and vessels impure, as a corpse does; the Gemara asks why the passage limits its effect. -/
namespace Talmud.NeedleImpureLikeTheCorpse
open Catalog

def words : List String := ["ולרב", "דאמר", "כגון", "שאבדה", "לו", "מחט", "טמא", "מת", "והכירה", "בבשר", "כיון", "דאמר", "מר", "בחלל", "חרב", "חרב", "הרי", "הוא", "כחלל", "אדם", "וכלים", "נמי", "ליטמא"]

abbrev likeCorpse (metal touchedDead : Bool) : Bool := metal && touchedDead
abbrev impartsToAll (likeTheCorpse personOrVessel : Bool) : Bool := likeTheCorpse && personOrVessel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["ולרב", "דאמר"]) else
  false

theorem textualCase (m t : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["בחלל", "חרב", "חרב", "הרי", "הוא", "כחלל"]) ∧
    (likeCorpse m t = true ↔ m = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["אדם", "וכלים", "נמי", "ליטמא"]) ∧
    (impartsToAll true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NeedleImpureLikeTheCorpse
