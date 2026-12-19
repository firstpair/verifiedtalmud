import VerifiedTalmud.Catalog
/-! 104b:4–5. Rav Yehuda asked his son Rav Yitzḥak to observe Ulla, and Abaye reported the brief formula. The objection starts with the normal opening and close and exceptions including a short blessing and a blessing joined to another. Test the normal pattern first. Record just whether “blessed” occurs at the beginning and end. The fourth blessing of grace after meals shares the opening-only form despite having its own place in the list. This gives three patterns among four rows. -/
namespace Talmud.ThreeClassesOfBlessings
open Catalog

def paragraph4 : List String := ["מיתיבי", "כל", "הברכות", "כולן", "פותח", "בברוך", "וחותם", "בהן", "בברוך", "חוץ", "מברכת", "מצות", "וברכת", "הפירות", "וברכה", "הסמוכה", "לחבירתה", "וברכה", "אחרונה", "שבקרית", "שמע"]
def paragraph5 : List String := ["שיש", "מהן", "פותח", "(בהן)", "בברוך", "ואין", "חותם", "בברוך", "ויש", "מהן", "שחותם", "בברוך", "ואין", "פותח", "בברוך", "והטוב", "והמטיב", "פותח", "בברוך", "ואינו", "חותם", "בברוך"]

def words : List String := paragraph4 ++ paragraph5
def context104bp2 : List String := ["עולא", "איקלע", "לפומבדיתא", "אמר", "ליה", "רב", "יהודה", "לרב", "יצחק", "ברי'", "זיל", "אמטי", "ליה", "כלכלה", "דפירי", "וחזי", "היכי", "אבדיל", "לא", "אזל", "שדר", "ליה", "לאביי", "כי", "אתא", "אביי", "א\"ל", "היכי", "אמר", "א\"ל", "ברוך", "המבדיל", "בין", "קודש", "לחול", "אמר", "ותו", "לא"]
inductive Formula where
  | ordinary | short | following | fourth
  deriving DecidableEq
def edges : Formula → Bool × Bool
  | .ordinary => (true,true)
  | .short | .fourth => (true,false)
  | .following => (false,true)
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context104bp2.drop 0).take 1 = ["עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context104bp2.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((context104bp2.drop 7).take 3 = ["לרב", "יצחק", "ברי'"]) else
  if p = «abaye» then decide ((context104bp2.drop 22).take 1 = ["לאביי"]) else
  false

theorem textualCase (f : Formula) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["פותח", "בברוך", "וחותם", "בהן", "בברוך"] ∧
     (words.drop 9).take 5 = ["חוץ", "מברכת", "מצות", "וברכת", "הפירות"] ∧
     (words.drop 14).take 3 = ["וברכה", "הסמוכה", "לחבירתה"]) ∧
    (((context104bp2.drop 30).take 5 = ["ברוך", "המבדיל", "בין", "קודש", "לחול"]) ∧ (edges f = (true,true) ↔ f = .ordinary)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Formula) :
    ((words.drop 25).take 4 = ["בברוך", "ואין", "חותם", "בברוך"] ∧
     (words.drop 31).take 5 = ["שחותם", "בברוך", "ואין", "פותח", "בברוך"] ∧
     (words.drop 36).take 7 = ["והטוב", "והמטיב", "פותח", "בברוך", "ואינו", "חותם", "בברוך"]) ∧
    (edges .short = edges .fourth ∧ edges f ≠ (false,false) ∧ (edges f = (false,true) ↔ f = .following)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeClassesOfBlessings
