import VerifiedTalmud.Catalog
/-! 22b:6–9. The first flag marks the moving lips, the second a complaint; Josiah was justifying the judgment against himself, not complaining. The first flag marks bone, the second passage through the wolves; the digested flesh is pure, the bones stay impure. -/
namespace Talmud.JeremiahAndTheWolves
open Catalog

def paragraph6 : List String := ["כי", "הוה", "ניחא", "נפשיה", "חזא", "ירמיהו", "שפוותיה", "דקא", "מרחשן", "אמר", "שמא", "ח\"ו", "מילתא", "דלא", "מהגנא", "אמר", "אגב", "צעריה", "גחין", "ושמעיה", "דקא", "מצדיק", "עליה", "דינא", "אנפשיה", "אמר", "(איכה", "א,", "יח)", "צדיק", "הוא", "ה'", "כי", "פיהו", "מריתי", "פתח", "עליה", "ההיא", "שעתא", "(איכה", "ד,", "כ)", "רוח", "אפינו", "משיח", "ה':"]
def paragraph7 : List String := ["מעשה", "וירדו", "זקנים", "מירושלים", "לעריהם", "כו'", "איבעיא", "להו", "כמלא", "תנור", "תבואה", "או", "דלמא", "כמלא", "תנור", "פת"]
def paragraph8 : List String := ["תא", "שמע", "כמלא", "פי", "תנור", "ועדיין", "תיבעי", "להו", "ככיסויא", "דתנורא", "או", "דלמא", "כי", "דרא", "דריפתא", "דהדר", "ליה", "לפומא", "דתנורא", "תיקו:"]
def paragraph9 : List String := ["ועוד", "גזרו", "תענית", "על", "שאכלו", "זאבים", "כו'", "אמר", "עולא", "משום", "ר'", "שמעון", "בן", "יהוצדק", "מעשה", "ובלעו", "זאבים", "שני", "תינוקות", "והקיאום", "דרך", "בית", "הרעי", "ובא", "מעשה", "לפני", "חכמים", "וטיהרו", "את", "הבשר", "וטמאו", "את", "העצמות:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev justifiesJudgment (lipsMoving complaining : Bool) := lipsMoving && !complaining
abbrev impureAfterWolves (isBone passedThrough : Bool) := isBone || !passedThrough

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 4).take 2 = ["חזא", "ירמיהו"]) else
  if p = «ulla» then decide ((words.drop 89).take 3 = ["אמר", "עולא", "משום"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 92).take 4 = ["ר'", "שמעון", "בן", "יהוצדק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «jeremiah» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 29).take 6 = ["צדיק", "הוא", "ה'", "כי", "פיהו", "מריתי"]) ∧
    (justifiesJudgment true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «jeremiah» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 109).take 6 = ["וטיהרו", "את", "הבשר", "וטמאו", "את", "העצמות:"]) ∧
    (impureAfterWolves true p = true ∧ impureAfterWolves false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JeremiahAndTheWolves
