import VerifiedTalmud.Catalog
/-! 49b:15. The first flag marks a false claim that denies money, the second a false oath. Where no money is denied, the bailee is exempt from the guilt offering of the bailee’s oath but liable for an oath on an utterance. The speaker is written ר"א, which may stand for Rabbi Eliezer or Rabbi Elazar, so no person is linked. They denied money, so their false oath is the oath of bailees, with its guilt offering, and not an oath on an utterance. -/
namespace Talmud.BaileeOathOfUtteranceException
open Catalog

def words : List String := ["ר\"א", "אומר", "כולן", "פטורין", "משבועת", "שומרין", "וחייבין", "משום", "שבועת", "ביטוי", "חוץ", "מאיני", "יודע", "מה", "אתה", "סח", "דשואל", "וגניבה", "ואבידה", "דנושא", "שכר", "ושבשוכר", "שהוא", "חייב", "שהרי", "כפרו", "ממון:"]

abbrev guiltLiable (deniedMoney falseOath : Bool) : Bool := deniedMoney && falseOath
abbrev utteranceLiable (deniedMoney falseOath : Bool) : Bool := falseOath && !deniedMoney

theorem textualCase (o : Bool) :
    ((words.drop 2).take 8 = ["כולן", "פטורין", "משבועת", "שומרין", "וחייבין", "משום", "שבועת", "ביטוי"]) ∧
    (guiltLiable false o = false ∧ utteranceLiable false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 24).take 2 = ["שהרי", "כפרו"]) ∧
    (guiltLiable true true = true ∧ utteranceLiable true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BaileeOathOfUtteranceException
