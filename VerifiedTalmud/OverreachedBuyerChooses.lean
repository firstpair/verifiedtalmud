import VerifiedTalmud.Catalog
/-! 49b:14. The amounts are in ma’a as the baraita gives them; one ma’a out of six is the sixth that counts as exploitation. The flag records that the buyer chooses to cancel the sale and take back all his money, rather than only the overcharge. -/
namespace Talmud.OverreachedBuyerChooses
open Catalog

def words : List String := ["תניא", "כוותיה", "דשמואל", "מי", "שהוטל", "עליו", "ידו", "על", "העליונה", "כיצד", "מכר", "לו", "שוה", "ה'", "בו'", "מי", "נתאנה", "לוקח", "יד", "לוקח", "על", "העליונה", "רצה", "אומר", "תן", "לי", "מעותי", "או", "תן", "לי", "מה", "שאוניתני", "מכר", "לו"]

def overcharge (paid worth : Nat) : Nat := paid - worth
def refund (wantsMoneyBack : Bool) (paid worth : Nat) : Nat := if wantsMoneyBack then paid else overcharge paid worth

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["כוותיה", "דשמואל"]) else
  false

theorem textualCase (p w : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 7 = ["מי", "נתאנה", "לוקח", "יד", "לוקח", "על", "העליונה"]) ∧
    (p = 6 → w = 5 → overcharge p w = 1 ∧ overcharge p w * 6 = p) := by
  refine ⟨by decide, ?_⟩
  unfold overcharge
  omega

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 10 = ["רצה", "אומר", "תן", "לי", "מעותי", "או", "תן", "לי", "מה", "שאוניתני"]) ∧
    (refund true 6 5 = 6 ∧ refund false 6 5 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OverreachedBuyerChooses
