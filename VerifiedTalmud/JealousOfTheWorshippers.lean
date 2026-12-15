import VerifiedTalmud.Catalog
/-! 54b:18–19. The first flag marks the worshipper, the second the idol itself. Why is God jealous of the worshippers and not of the idol? The king is angry at the son who swears by the dog, not at the dog. -/
namespace Talmud.JealousOfTheWorshippers
open Catalog

def paragraph18 : List String := ["שאל", "פלוספוס", "אחד", "את", "ר\"ג", "כתוב", "בתורתכם", "(דברים", "ד,", "כד)", "כי", "ה'", "אלהיך", "אש", "אוכלה", "הוא", "אל", "קנא", "מפני", "מה", "מתקנא", "בעובדיה", "ואין", "מתקנא", "בה"]
def paragraph19 : List String := ["אמר", "לו", "אמשול", "לך", "משל", "למה\"ד", "למלך", "בשר", "ודם", "שהיה", "לו", "בן", "אחד", "ואותו", "הבן", "היה", "מגדל", "לו", "את", "הכלב", "והעלה", "לו", "שם", "על", "שם", "אביו", "וכשהוא", "נשבע", "אומר", "בחיי", "כלב", "אבא", "כששמע", "המלך", "על", "מי", "הוא", "כועס", "על", "הבן", "הוא", "כועס", "או", "על", "הכלב", "הוא", "כועס", "הוי", "אומר", "על", "הבן", "הוא", "כועס"]

def words : List String := paragraph18 ++ paragraph19
abbrev blamed (worshipper object : Bool) : Bool := worshipper && !object

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 2 = ["את", "ר\"ג"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 7 = ["מפני", "מה", "מתקנא", "בעובדיה", "ואין", "מתקנא", "בה"]) ∧
    (blamed true false = true ∧ blamed w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 57).take 6 = ["כששמע", "המלך", "על", "מי", "הוא", "כועס"]) ∧
    (blamed true false = true ∧ blamed false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.JealousOfTheWorshippers
