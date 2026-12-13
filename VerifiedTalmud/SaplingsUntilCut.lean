import VerifiedTalmud.Catalog
/-! 28b:5. Bar Padda’s repeated redemption before cutting, followed by each opinion’s count of further redemptions. -/
namespace Talmud.SaplingsUntilCut
open Catalog

def words : List String := ["הרי", "נטיעות", "האלו", "קרבן", "כו':", "ולעולם", "אמר", "בר", "פדא", "פדאן", "חוזרות", "וקודשות", "פדאן", "חוזרות", "וקודשות", "עד", "שיקצצו", "נקצצו", "פודן", "פעם", "אחת", "ודיו", "ועולא", "אמר", "כיון", "שנקצצו", "שוב", "אין", "פודן"]

def beforeCut : Nat → Bool
  | 0 => true
  | n+1 => beforeCut n
def remaining (p : Person) (n : Nat) := if p = «bar-padda» ∧ beforeCut n then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 6).take 3 = ["אמר", "בר", "פדא"]) else
  if p = «ulla» then decide ((words.drop 22).take 1 = ["ועולא"]) else
  false

theorem recurs (n : Nat) :
    (inPassage «bar-padda» = true ∧
     (words.drop 9).take 3 = ["פדאן", "חוזרות", "וקודשות"] ∧
     (words.drop 15).take 2 = ["עד", "שיקצצו"]) ∧
    (beforeCut n = true) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem afterCut (n : Nat) :
    (inPassage «bar-padda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 5 = ["נקצצו", "פודן", "פעם", "אחת", "ודיו"] ∧
     (words.drop 24).take 5 = ["כיון", "שנקצצו", "שוב", "אין", "פודן"]) ∧
    (remaining «bar-padda» n = 1 ∧ remaining «ulla» n = 0) := by
  refine ⟨by decide, ?_⟩
  have h : beforeCut n = true := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [remaining, remaining, h]
  decide

end Talmud.SaplingsUntilCut
