import VerifiedTalmud.Catalog
/-! 67a:14–16. In Rabbi Shimon’s camp derivation an internal source favors one side while sprinkling on days three and seven favors the other. Contrast the creeping-animal case, where that particular rebuttal drops away. Leave the further objection open. The continuation invokes Rav Huna’s rule for the first observation. Once an involuntary event is possible on both sides, it is no longer a distinguishing feature. Restrict this answer to the compared first occurrence. -/
namespace Talmud.TwoChallengesToTheCampComparison
open Catalog

def paragraph14 : List String := ["מאי", "חומריה", "דזב", "מטמא", "מת", "שכן", "טומאה", "יוצאה", "עליו", "מגופו", "אדרבה", "טמא", "מת", "חמור", "שכן", "טעון", "הזאה", "שלישי", "ושביעי"]
def paragraph15 : List String := ["אמר", "קרא", "טמא", "וכל", "טמא", "לרבות", "טמא", "שרץ", "וזב", "חמור", "מטמא", "שרץ"]
def paragraph16 : List String := ["ומאי", "חומריה", "כדאמרן", "אדרבה", "שרץ", "חמור", "שכן", "מטמא", "באונס", "אמרי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def context67ap12 : List String := ["ר\"ש", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "יאמר", "טמאי", "מת", "ואל", "יאמר", "טמאי", "זב", "ואני", "אומר", "טמאי", "מתים", "משתלחין", "זבין", "לא", "כ\"ש", "למה", "נאמר", "זב", "ליתן", "לו", "מחנה", "שניה"]
def context67bp1 : List String := ["כי", "האי", "גוונא", "זב", "נמי", "טמויי", "מטמי", "באונס", "כדרב", "הונא", "דאמר", "רב", "הונא", "ראיה", "ראשונה", "של", "זב", "מטמאה", "באונס"]
def uncontested (internal sprinkling forcedOnlyThere : Bool) :=
  internal && !sprinkling && !forcedOnlyThere
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context67ap12.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rav-huna» then decide ((context67bp1.drop 11).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["טומאה", "יוצאה", "עליו", "מגופו"] ∧
     (words.drop 16).take 3 = ["הזאה", "שלישי", "ושביעי"] ∧
     (words.drop 24).take 3 = ["לרבות", "טמא", "שרץ"]) ∧
    (uncontested true true f = false ∧ uncontested true false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (also : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 34).take 3 = ["אדרבה", "שרץ", "חמור"] ∧
     (words.drop 37).take 4 = ["שכן", "מטמא", "באונס", "אמרי"]) ∧
    (((context67bp1.drop 13).take 6 = ["ראיה", "ראשונה", "של", "זב", "מטמאה", "באונס"]) ∧ (uncontested true false (!also) = also)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases also <;> decide

end Talmud.TwoChallengesToTheCampComparison
