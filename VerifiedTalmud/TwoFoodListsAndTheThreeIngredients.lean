import VerifiedTalmud.Catalog
/-! 42a:18–19, 42a:20, 42a:21. Read the list as pairing each reported effect with a distinct ingredient. This tests the attribution in the baraita without endorsing the physiological claims. For a quantity divisible into five hundred equal parts, remove a single part once. No assumption is made about repeated losses. Use the continuation to refine each description to fine flour, the specified goat and very aged wine. Test the entire three-item description against the first two alone. -/
namespace Talmud.TwoFoodListsAndTheThreeIngredients
open Catalog

def paragraph18 : List String := ["גמ׳", "ת\"ר", "שלשה", "דברים", "נאמרים", "בכותח", "הבבלי", "מטמטם", "את", "הלב", "ומסמא", "את", "העינים", "ומכחיש", "את", "הגוף"]
def paragraph19 : List String := ["מטמטם", "את", "הלב", "משום", "נסיובי", "דחלבא", "ומסמא", "את", "העינים", "משום", "מילחא", "ומכחיש", "את", "הגוף", "משום", "קומניתא", "דאומא"]
def paragraph20 : List String := ["ת\"ר", "ג'", "דברים", "מרבין", "הזבל", "וכופפין", "את", "הקומה", "ונוטלין", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם", "אלו", "הן", "פת", "קיבר", "ושכר", "חדש", "וירק", "חי"]
def paragraph21 : List String := ["ת\"ר", "שלשה", "דברים", "ממעטין", "את", "הזבל", "וזוקפין", "את", "הקומה", "ומאירין", "את", "העינים", "אלו", "הן", "פת", "נקייה", "בשר", "שמן", "ויין", "ישן", "פת", "נקייה"]
def context42bp1 : List String := ["דסמידא", "בשר", "שמן", "דצפירתא", "דלא", "אפתח", "יין", "ישן", "עתיק", "עתיקי"]
def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21

inductive Effect where
  | heart | sight | strength
  deriving DecidableEq
inductive Ingredient where
  | whey | salt | mold
  deriving DecidableEq
def source : Effect → Ingredient
  | .heart => .whey
  | .sight => .salt
  | .strength => .mold
def inBetterList (refined fatty aged : Bool) := refined && fatty && aged

theorem pairing (a b : Effect) :
    ((words.drop 2).take 5 = ["שלשה", "דברים", "נאמרים", "בכותח", "הבבלי"] ∧
     (words.drop 19).take 3 = ["משום", "נסיובי", "דחלבא"] ∧
     (words.drop 25).take 2 = ["משום", "מילחא"] ∧
     (words.drop 30).take 3 = ["משום", "קומניתא", "דאומא"]) ∧
    (source a = source b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem onePart (n : Nat) :
    ((words.drop 41).take 8 = ["ונוטלין", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם"]) ∧
    (500*n - n = 499*n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem qualifications (r f a : Bool) :
    ((context42bp1.drop 0).take 10 = ["דסמידא", "בשר", "שמן", "דצפירתא", "דלא", "אפתח", "יין", "ישן", "עתיק", "עתיקי"] ∧
     (words.drop 69).take 8 = ["אלו", "הן", "פת", "נקייה", "בשר", "שמן", "ויין", "ישן"]) ∧
    (inBetterList r f a ≠ (r && f) ↔ r = true ∧ f = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> cases a <;> decide

end Talmud.TwoFoodListsAndTheThreeIngredients
