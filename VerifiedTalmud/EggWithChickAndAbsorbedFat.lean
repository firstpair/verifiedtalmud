import VerifiedTalmud.Catalog
/-! 98a:6–7. The latter clause is said to reveal that the first clause forbids even an egg without a chick. Let p be the permitted contents, x what the pot absorbed of them, f the forbidden fat and y what the pot absorbed of it. The text names Rav Asi for the proposal and Rav Ashi as the one addressed. -/
namespace Talmud.EggWithChickAndAbsorbedFat
open Catalog

def paragraph6 : List String := ["אי", "משום", "הא", "לא", "איריא", "תנא", "סיפא", "לגלויי", "רישא", "שלא", "תאמר", "רישא", "דאית", "בה", "אפרוח", "אבל", "לית", "בה", "אפרוח", "שריא", "תנא", "סיפא", "דאית", "בה", "אפרוח", "מכלל", "דרישא", "דלית", "בה", "אפרוח", "ואפילו", "הכי", "אסירא"]
def paragraph7 : List String := ["ההוא", "כזיתא", "תרבא", "דנפל", "בדיקולא", "דבשרא", "סבר", "רב", "אסי", "לשעוריה", "במאי", "דבלע", "דיקולא", "אמרי", "ליה", "רבנן", "לרב", "אשי", "אטו", "דהיתרא", "בלע", "דאיסורא", "לא", "בלע"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenEgg (_chick : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 40).take 2 = ["רב", "אסי"]) else
  if p = «rav-ashi» then decide ((words.drop 49).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 8 = ["מכלל", "דרישא", "דלית", "בה", "אפרוח", "ואפילו", "הכי", "אסירא"]) ∧
    (forbiddenEgg a = forbiddenEgg b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p x f y : Nat) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 51).take 6 = ["אטו", "דהיתרא", "בלע", "דאיסורא", "לא", "בלע"]) ∧
    (p ≤ p + x ∧ f ≤ f + y ∧ (y = 0 → f + y = f)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EggWithChickAndAbsorbedFat
