import VerifiedTalmud.Catalog
/-! 6b:7–8. Kinds: 1 offspring, 2 substitute, 3 owners died, 4 owners atoned, 5 year passed. The community designates no females, makes no substitutions and does not die, so kinds 1 to 3 never apply to it. Rabbi Shimon is named only as an abbreviation and is not linked. The flag says the rule is inferred from the explicit kinds. Without it the last two could apply to a communal offering; inferring the unclear from the explicit, they too apply only to an individual. -/
namespace Talmud.FiveSinOfferingsLeftToDie
open Catalog

def paragraph7 : List String := ["ת\"ש", "דתניא", "ר\"ש", "אומר", "חמש", "חטאות", "מתות", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "וחטאת", "שנתכפרו", "בעליה", "וחטאת", "שעברה", "שנתה", "ואי", "אתה", "יכול", "לומר", "ולד", "חטאת", "בצבור", "שאין", "צבור", "מפרישין", "נקבה", "ואי", "אתה", "יכול", "לומר", "תמורת", "חטאת", "בצבור", "שאין", "תמורה", "בצבור", "ואי", "אתה", "יכול", "לומר", "חטאת", "שמתו", "בעליה", "בצבור", "שאין", "צבור", "מתים"]
def paragraph8 : List String := ["שנתכפרו", "בעליה", "ושעברה", "שנתה", "לא", "שמענו", "יכול", "ימותו", "אמרת", "ילמוד", "סתום", "מן", "המפורש", "מה", "מצינו", "בולד", "חטאת", "ותמורת", "חטאת", "ושמתו", "בעליה", "ביחיד", "דברים", "אמורים", "ולא", "בצבור", "אף", "שנתכפרו", "בעליה", "ושעברה", "שנתה", "ביחיד", "דברים", "אמורים", "ולא", "בצבור"]

def words : List String := paragraph7 ++ paragraph8
abbrev appliesToCommunity (kind : Nat) (inferredFromExplicit : Bool) : Bool := decide (kind ≥ 4) && !inferredFromExplicit

theorem textualCase  :
    ((words.drop 4).take 3 = ["חמש", "חטאות", "מתות"]) ∧
    (appliesToCommunity 1 false = false ∧ appliesToCommunity 2 false = false ∧ appliesToCommunity 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 60).take 5 = ["אמרת", "ילמוד", "סתום", "מן", "המפורש"]) ∧
    (appliesToCommunity 4 true = false ∧ appliesToCommunity 5 true = false ∧ appliesToCommunity 4 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSinOfferingsLeftToDie
