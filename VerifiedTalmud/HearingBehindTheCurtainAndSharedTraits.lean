import VerifiedTalmud.Catalog
/-! 16a:5–8. Use overhearing in place of independent foreknowledge. Eating and drinking count as one trait. Compare the human-like traits of demons with the animal-like traits of humans. The third item differs. -/
namespace Talmud.HearingBehindTheCurtainAndSharedTraits
open Catalog

def paragraph5 : List String := ["ת\"ר", "ששה", "דברים", "נאמרו", "בשדים", "שלשה", "כמלאכי", "השרת", "ושלשה", "כבני", "אדם", "שלשה", "כמלאכי", "השרת", "יש", "להם", "כנפים", "כמלאכי", "השרת", "וטסין", "מסוף", "העולם", "ועד", "סופו", "כמלאכי", "השרת", "ויודעין", "מה", "שעתיד", "להיות", "כמלאכי", "השרת"]
def paragraph6 : List String := ["יודעין", "ס\"ד", "אלא", "שומעין", "מאחורי", "הפרגוד", "כמלאכי", "השרת"]
def paragraph7 : List String := ["ושלשה", "כבני", "אדם", "אוכלין", "ושותין", "כבני", "אדם", "פרין", "ורבין", "כבני", "אדם", "ומתים", "כבני", "אדם"]
def paragraph8 : List String := ["ששה", "דברים", "נאמרו", "בבני", "אדם", "שלשה", "כמלאכי", "השרת", "שלשה", "כבהמה", "שלשה", "כמלאכי", "השרת", "יש", "להם", "דעת", "כמלאכי", "השרת", "ומהלכין", "בקומה", "זקופה", "כמלאכי", "השרת", "ומספרים", "בלשון", "הקדש", "כמלאכי", "השרת", "שלשה", "כבהמה", "אוכלין", "ושותין", "כבהמה", "ופרין", "ורבין", "כבהמה", "ומוציאין", "רעי", "כבהמה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
inductive Trait where | wings | flight | hearing | food | offspring | mortality | waste deriving DecidableEq
open Trait
abbrev angelLike : List Trait := [wings,flight,hearing]
abbrev humanLike : List Trait := [food,offspring,mortality]
abbrev animalLike : List Trait := [food,offspring,waste]

theorem textualCase  :
    ((words.drop 5).take 6 = ["שלשה", "כמלאכי", "השרת", "ושלשה", "כבני", "אדם"] ∧
     (words.drop 34).take 6 = ["אלא", "שומעין", "מאחורי", "הפרגוד", "כמלאכי", "השרת"] ∧
     (words.drop 51).take 3 = ["ומתים", "כבני", "אדם"]) ∧
    ((angelLike ++ humanLike).length = 6 ∧ hearing ∈ angelLike ∧ (angelLike ++ humanLike).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Trait) :
    ((words.drop 82).take 11 = ["שלשה", "כבהמה", "אוכלין", "ושותין", "כבהמה", "ופרין", "ורבין", "כבהמה", "ומוציאין", "רעי", "כבהמה:"]) ∧
    ((t ∈ humanLike ∧ t ∈ animalLike) ↔ t = food ∨ t = offspring) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HearingBehindTheCurtainAndSharedTraits
