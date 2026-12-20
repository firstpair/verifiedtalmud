import VerifiedTalmud.Catalog
/-! 58b:7–8, 58b:14, 58b:17, 58b:26. For the account of Adam and Cain, let the third flag require the founding justification to remain current. The rejoinder allows the initial permission to persist after that reason falls away. Keep the act fixed across the two populations in the initial attribution to Rabbi Elazar in Rabbi Ḥanina’s name. Test an exemption for the Israelite alongside liability under the other rule. Rava’s replacement changes the case. The aligned account gives two successive blows. Use the order Egyptian, Israelite, Moses as three role labels. Distinguish the actor in the initial offense from the responder, while identifying the first actor as the later object. Test the classification proposed after Reish Lakish’s statement. The courts example combines an affirmative and a restrictive aspect, unlike a purely active duty. -/
namespace Talmud.PermanenceScopeAndTheSeven
open Catalog

def paragraph7 : List String := ["ת\"ש", "מפני", "מה", "לא", "נשא", "אדם", "את", "בתו", "כדי", "שישא", "קין", "את", "אחותו", "שנאמר", "(תהלים", "פט,", "ג)", "כי", "אמרתי", "עולם", "חסד", "יבנה", "הא", "לאו", "הכי", "אסירא"]
def paragraph8 : List String := ["כיון", "דאשתרי", "אשתרי"]
def paragraph14 : List String := ["א\"ר", "אלעזר", "א\"ר", "חנינא", "בן", "נח", "שבא", "על", "אשתו", "שלא", "כדרכה", "חייב", "שנאמר", "(בראשית", "ב,", "כד)", "ודבק", "ולא", "שלא", "כדרכה"]
def paragraph17 : List String := ["א\"ר", "חנינא", "עובד", "כוכבים", "שהכה", "את", "ישראל", "חייב", "מיתה", "שנאמר", "(שמות", "ב,", "יב)", "ויפן", "כה", "וכה", "וירא", "כי", "אין", "איש", "[ויך", "את", "המצרי]", "וגו'"]
def paragraph26 : List String := ["וליחשבה", "גבי", "ז'", "מצות", "כי", "קא", "חשיב", "שב", "ואל", "תעשה", "קום", "עשה", "לא", "קא", "חשיב"]
def context58bp16 : List String := ["אלא", "אמר", "רבא", "בן", "נח", "שבא", "על", "אשת", "חבירו", "שלא", "כדרכה", "פטור", "מאי", "טעמא", "באשתו", "ולא", "באשת", "חבירו", "ודבק", "ולא", "שלא", "כדרכה"]
def context58bp25 : List String := ["ואר\"ל", "עובד", "כוכבים", "ששבת", "חייב", "מיתה", "שנא'", "(בראשית", "ח,", "כב)", "ויום", "ולילה", "לא", "ישבותו", "ואמר", "מר", "אזהרה", "שלהן", "זו", "היא", "מיתתן", "אמר", "רבינא", "אפי'", "שני", "בשבת"]
def context58bp15 : List String := ["אמר", "רבא", "מי", "איכא", "מידי", "דישראל", "לא", "מיחייב", "וכותי", "מיחייב"]
def context59ap1 : List String := ["והא", "דינין", "קום", "עשה", "הוא", "וקא", "חשיב", "קום", "עשה", "ושב", "אל", "תעשה", "נינהו"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph14 ++ paragraph17 ++ paragraph26

def persists (original now needed : Bool) := now || (original && !needed)
def listed (positive negative : Bool) := negative || (positive && negative)
def excludedByComparison (first second : Bool) := !first && second

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 5).take 1 = ["אדם"]) else
  if p = «cain» then decide ((words.drop 10).take 1 = ["קין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 1 = ["אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 32).take 1 = ["חנינא"]) else
  if p = «rava» then decide ((context58bp16.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context58bp25.drop 0).take 1 = ["ואר\"ל"]) else
  false

theorem foundingException (o n : Bool) :
    (inPassage «adam» = true ∧
     inPassage «cain» = true ∧
     (words.drop 1).take 12 = ["מפני", "מה", "לא", "נשא", "אדם", "את", "בתו", "כדי", "שישא", "קין", "את", "אחותו"] ∧
     (words.drop 26).take 3 = ["כיון", "דאשתרי", "אשתרי"]) ∧
    (persists o n false ≠ persists o n true ↔ o = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

theorem scopeChallenge (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     (context58bp15.drop 2).take 8 = ["מי", "איכא", "מידי", "דישראל", "לא", "מיחייב", "וכותי", "מיחייב"] ∧
     (words.drop 45).take 4 = ["ודבק", "ולא", "שלא", "כדרכה"]) ∧
    (excludedByComparison a b = true ↔ a ≠ b ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem citation :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 53).take 3 = ["שהכה", "את", "ישראל"] ∧
     (words.drop 69).take 3 = ["[ויך", "את", "המצרי]"]) ∧
    (let first := (0,1); let response := (2,0); first.1 = response.2 ∧ first.1 ≠ response.1 ∧ first.2 ≠ response.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem classification (p n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context59ap1.drop 7).take 6 = ["קום", "עשה", "ושב", "אל", "תעשה", "נינהו"] ∧
     (words.drop 77).take 11 = ["כי", "קא", "חשיב", "שב", "ואל", "תעשה", "קום", "עשה", "לא", "קא", "חשיב"]) ∧
    ((listed p n = true ∧ p = true) ↔ p = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

end Talmud.PermanenceScopeAndTheSeven
