import VerifiedTalmud.Catalog
/-! 3b:15. Compare Abaye’s proposed animal inference on the next side with the stated exemptions. Giving all animals the same treatment would extend the result to firstborn clean animals. The opening question separates human from animal substitution. Rava’s reading first applies the inference to the Levites themselves, then ties donkey redemption to human redemption. The two agree without a blanket animal exemption. -/
namespace Talmud.WhomTheLevitesExempt
open Catalog

def words : List String := ["מתני׳", "כהנים", "ולוים", "פטורין", "מק\"ו", "אם", "פטרו", "את", "של", "ישראל", "במדבר", "דין", "הוא", "שיפטרו", "את", "של", "עצמן:"]
def context4ap1 : List String := ["גמ׳", "אינהו", "פטרי", "אדם", "אדם", "פטר", "בהמה", "בהמה", "פטרה", "דכתיב", "(במדבר", "ג,", "מה)", "קח", "את", "הלוים", "תחת", "בכור", "בבני", "ישראל", "ואת", "בהמת", "הלוים", "תחת", "בהמתם"]
def context4ap2 : List String := ["אמר", "אביי", "הכי", "קאמר", "כהנים", "ולוים", "פטורין", "בהמתם", "מקל", "וחומר", "אם", "הפקיעה", "בהמתם", "של", "לוים", "בהמה", "של", "ישראל", "במדבר", "דין", "הוא", "שתפקיע", "את", "של", "עצמן"]
def context4ap5 : List String := ["אלא", "אמר", "רבא", "הכי", "קתני", "כהנים", "ולוים", "פטרו", "הן", "עצמן", "מקל", "וחומר", "אם", "הפקיעה", "קדושתן", "של", "לוים", "קדושת", "של", "ישראל", "במדבר", "לא", "יפקיע", "את", "של", "עצמן"]
def context4ap6 : List String := ["אשכחן", "אדם", "בהמה", "טמאה", "מנלן", "אמר", "קרא", "(במדבר", "יח,", "טו)", "אך", "פדה", "תפדה", "את", "בכור", "האדם", "ואת", "בכור", "הבהמה", "הטמאה", "תפדה", "כל", "שישנו", "בבכור", "אדם", "ישנו", "בבכור", "בהמה", "טמאה", "וכל", "שאינו", "בבכור", "אדם", "אינו", "בבכור", "בהמה", "טמאה"]
def context4ap4 : List String := ["ועוד", "אם", "איתא", "אפילו", "מבכור", "בהמה", "טהורה", "נפטרו", "אלמה", "תנן", "לא", "נפטרו", "מבכור", "בהמה", "טהורה", "אלא", "מפדיון", "הבן", "ופטר", "חמור"]


inductive Firstborn where
  | son | donkey | cleanAnimal
  deriving DecidableEq
def inferred (broad : Bool) : Firstborn → Bool
  | .cleanAnimal => broad
  | _ => true

theorem scope (x : Firstborn) :
    ((context4ap2.drop 0).take 4 = ["אמר", "אביי", "הכי", "קאמר"] ∧
     (context4ap4.drop 10).take 5 = ["לא", "נפטרו", "מבכור", "בהמה", "טהורה"] ∧
     (words.drop 1).take 4 = ["כהנים", "ולוים", "פטורין", "מק\"ו"]) ∧
    (inferred true x ≠ inferred false x ↔ x = .cleanAnimal) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem link :
    ((context4ap1.drop 3).take 6 = ["אדם", "אדם", "פטר", "בהמה", "בהמה", "פטרה"] ∧
     (context4ap5.drop 0).take 5 = ["אלא", "אמר", "רבא", "הכי", "קתני"] ∧
     (context4ap6.drop 29).take 8 = ["וכל", "שאינו", "בבכור", "אדם", "אינו", "בבכור", "בהמה", "טמאה"] ∧
     (words.drop 5).take 12 = ["אם", "פטרו", "את", "של", "ישראל", "במדבר", "דין", "הוא", "שיפטרו", "את", "של", "עצמן:"]) ∧
    (inferred false .son = true ∧ inferred false .donkey = inferred false .son ∧ inferred false .cleanAnimal ≠ inferred false .donkey) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhomTheLevitesExempt
