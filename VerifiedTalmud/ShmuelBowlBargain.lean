import VerifiedTalmud.Catalog
/-! 113b:10. Let the agreed price exceed the amount paid by the single coin the story mentions. Assume the iron value is below the gold value and the payment does not exceed the iron price. The story illustrates Shmuel’s rule about another’s error. -/
namespace Talmud.ShmuelBowlBargain
open Catalog

def words : List String := ["אמר", "שמואל", "טעותו", "מותרת", "כי", "הא", "דשמואל", "זבן", "מכותי", "לקנא", "דדהבא", "במר", "דפרזלא", "בד'", "זוזי", "ואבלע", "ליה", "חד", "זוזא"]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (paid price : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 4 = ["ואבלע", "ליה", "חד", "זוזא"]) ∧
    (paid + 1 = price → paid < price) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (iron gold paid : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["לקנא", "דדהבא", "במר", "דפרזלא"]) ∧
    (iron < gold → paid ≤ iron → paid < gold) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShmuelBowlBargain
