import VerifiedTalmud.Catalog
/-! 80a:4–6. Rav rules that when the people are half pure and half impure, one of the pure is made impure with a creeping animal; from n and n the split becomes n−1 and n+1, and the impure become the majority. The flags mark that the impure are a majority and that the majority depends on a single person. Rabbi Elazar ben Matya holds that a single person does not tip the community; so the whole community does not offer in impurity. -/
namespace Talmud.HalfPureHalfImpureForThePesach
open Catalog

def paragraph4 : List String := ["איתמר", "היו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "אמר", "רב", "מטמאין", "אחד", "מהן", "בשרץ"]
def paragraph5 : List String := ["ואמאי", "ניעבדו", "הני", "לחודייהו", "והני", "לחודייהו", "דהא", "אמר", "רב", "הללו", "עושין", "לעצמן", "והללו", "עושין", "לעצמן", "אמרי", "הכא", "במאי", "עסקינן", "כגון", "שהיו", "טמאין", "עודפין", "על", "הטהורין", "אחד"]
def paragraph6 : List String := ["אי", "הכי", "הוו", "להו", "רובא", "טמאים", "ניעבדו", "כולהו", "בטומאה", "סבר", "לה", "כר\"א", "בן", "מתיא", "דאמר", "אין", "היחיד", "מכריע", "את", "הציבור", "לטומאה", "אי", "הכי", "הדר", "קושיין", "לדוכתיה", "ניעבדו", "הני", "לחודייהו", "והני", "לחודייהו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev majorityImpure (pure impure : Nat) : Bool := decide (pure < impure)
abbrev allImpure (majority singleTips : Bool) : Bool := majority && !singleTips

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["אמר", "רב"]) else
  if p = «rebbi-eleazar-b-matthias» then decide ((words.drop 50).take 3 = ["כר\"א", "בן", "מתיא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 9).take 4 = ["מטמאין", "אחד", "מהן", "בשרץ"]) ∧
    (n ≥ 1 → majorityImpure (n - 1) (n + 1) = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [majorityImpure]
  omega

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 54).take 6 = ["אין", "היחיד", "מכריע", "את", "הציבור", "לטומאה"]) ∧
    (allImpure m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HalfPureHalfImpureForThePesach
