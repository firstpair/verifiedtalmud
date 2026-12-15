import VerifiedTalmud.Catalog
/-! 5a:1–2. Use the suggested publicity distinction to avoid transferring a private precedent automatically. Track independent precedents under the two objections, without judging the prospects of repentance. -/
namespace Talmud.IndividualAndPublicPrecedentsForRepentance
open Catalog

def paragraph1 : List String := ["לומר", "לך", "שאם", "חטא", "יחיד", "אומרים", "לו", "כלך", "אצל", "יחיד", "ואם", "חטאו", "צבור", "אומרים", "לו", "כלך", "אצל", "צבור"]
def paragraph2 : List String := ["וצריכא", "דאי", "אשמועינן", "יחיד", "משום", "דלא", "מפרסם", "חטאיה", "אבל", "צבור", "דמפרסם", "חטאיהו", "אימא", "לא", "ואי", "אשמועינן", "צבור", "משום", "דנפישי", "רחמייהו", "אבל", "יחיד", "דלא", "אלימא", "זכותיה", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev precedent (community individualCase publicCase : Bool) := if community then publicCase else individualCase

theorem textualCase (c : Bool) :
    ((words.drop 2).take 8 = ["שאם", "חטא", "יחיד", "אומרים", "לו", "כלך", "אצל", "יחיד"] ∧
     (words.drop 26).take 6 = ["אבל", "צבור", "דמפרסם", "חטאיהו", "אימא", "לא"]) ∧
    (precedent c true false = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i p : Bool) :
    ((words.drop 32).take 6 = ["ואי", "אשמועינן", "צבור", "משום", "דנפישי", "רחמייהו"] ∧
     (words.drop 38).take 8 = ["אבל", "יחיד", "דלא", "אלימא", "זכותיה", "אימא", "לא", "צריכא"]) ∧
    ((precedent false i p && precedent true i p) = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.IndividualAndPublicPrecedentsForRepentance
