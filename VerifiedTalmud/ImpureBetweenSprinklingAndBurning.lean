import VerifiedTalmud.Catalog
/-! 102b:6–8. The first flag marks a priest pure when the blood is sprinkled and the second one pure when the fats are burned. By inference from the mishna, purity at the sprinkling is what counts. Abba Shaul requires purity from the sprinkling until the burning of the fats. Rav Ashi’s question about a priest who became impure in between is left unresolved and is not modeled. -/
namespace Talmud.ImpureBetweenSprinklingAndBurning
open Catalog

def paragraph6 : List String := ["אפי'", "טמא", "בשעת", "זריקת", "דמים", "וטהור", "בשעת", "הקטר", "חלבים", "אינו", "חולק:", "הא", "טהור", "בשעת", "זריקת", "דמים", "וטמא", "בשעת", "הקטר", "חלבים", "חולק"]
def paragraph7 : List String := ["מתניתין", "דלא", "כאבא", "שאול", "דתניא", "אבא", "שאול", "אומר", "לעולם", "אינו", "אוכל", "עד", "שיהא", "טהור", "משעת", "זריקה", "עד", "שעת", "הקטר", "חלבים", "דאמר", "קרא", "(ויקרא", "ז,", "לג)", "המקריב", "את", "דם", "השלמים", "ואת", "החלב", "דאפי'", "הקטר", "חלבים", "נמי", "בעי:"]
def paragraph8 : List String := ["בעי", "רב", "אשי", "נטמא", "בינתיים", "מהו", "בשעת", "זריקה", "ובשעת", "הקטרה", "בעינן", "והאיכא", "או", "דלמא", "עד", "שיהא", "טהור", "משעת", "זריקה", "ועד", "שעת", "הקטר", "חלבים", "תיקו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sharesMishna (pureAtSprinkling pureAtBurning : Bool) := pureAtSprinkling
abbrev sharesAbbaShaul (pureAtSprinkling pureAtBurning : Bool) := pureAtSprinkling && pureAtBurning

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 26).take 3 = ["אבא", "שאול", "אומר"]) else
  if p = «rav-ashi» then decide ((words.drop 57).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 10 = ["הא", "טהור", "בשעת", "זריקת", "דמים", "וטמא", "בשעת", "הקטר", "חלבים", "חולק"]) ∧
    (sharesMishna true b = true ∧ sharesMishna false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 11 = ["אבא", "שאול", "אומר", "לעולם", "אינו", "אוכל", "עד", "שיהא", "טהור", "משעת", "זריקה"]) ∧
    (sharesAbbaShaul s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ImpureBetweenSprinklingAndBurning
