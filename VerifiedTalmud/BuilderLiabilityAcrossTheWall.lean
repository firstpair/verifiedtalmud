import VerifiedTalmud.Catalog
/-! 98b:15. Model damage to entrusted material. Direct damage to the stones suffices independently of a separate collapse. Isolate the indirect collapse. Causation by the work is precisely what changes the default exemption. -/
namespace Talmud.BuilderLiabilityAcrossTheWall
open Catalog

def words : List String := ["מתני׳", "נתן", "לאומנין", "לתקן", "וקלקלו", "חייבין", "לשלם", "נתן", "לחרש", "שידה", "תיבה", "ומגדל", "לתקן", "וקלקל", "חייב", "לשלם", "והבנאי", "שקיבל", "עליו", "לסתור", "את", "הכותל", "ושיבר", "האבנים", "או", "שהזיקן", "חייב", "לשלם", "היה", "סותר", "מצד", "זה", "ונפל", "מצד", "אחר", "פטור", "ואם", "מחמת", "המכה", "חייב:"]

abbrev pays143 (directDamage otherSide caused : Bool) := directDamage || (otherSide && caused)

theorem textualCase (o c : Bool) :
    ((words.drop 1).take 6 = ["נתן", "לאומנין", "לתקן", "וקלקלו", "חייבין", "לשלם"] ∧
     (words.drop 22).take 6 = ["ושיבר", "האבנים", "או", "שהזיקן", "חייב", "לשלם"]) ∧
    (pays143 true o c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 32).take 8 = ["ונפל", "מצד", "אחר", "פטור", "ואם", "מחמת", "המכה", "חייב:"]) ∧
    (pays143 false true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BuilderLiabilityAcrossTheWall
