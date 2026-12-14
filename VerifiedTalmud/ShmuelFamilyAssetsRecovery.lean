import VerifiedTalmud.Catalog
/-! 79b:7. For the stated post-divorce concession assume a fixed valuation and payment from available funds. Determine the minimum supplement needed to meet that valuation. Applying a second payment to the outstanding amount has the same effect as pooling both contributions. The calculation does not value family prestige. -/
namespace Talmud.ShmuelFamilyAssetsRecovery
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "חייא", "אמר", "שמואל", "הלכה", "כחנניה", "אמר", "רבא", "אמר", "רב", "נחמן", "אע\"ג", "דאמר", "שמואל", "הלכה", "כחנניה", "מודה", "חנניה", "שאם", "נתגרשה", "נותנת", "דמים", "ונוטלתן", "מפני", "שבח", "בית", "אביה"]

def shortfall (price available : Nat) := price - available

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 1 = ["נחמן"]) else
  false

theorem textualCase (p a n : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "הונא", "בר", "חייא", "אמר", "שמואל"] ∧
     (words.drop 9).take 5 = ["אמר", "רבא", "אמר", "רב", "נחמן"] ∧
     (words.drop 21).take 5 = ["שאם", "נתגרשה", "נותנת", "דמים", "ונוטלתן"]) ∧
    (shortfall p a ≤ n ↔ p ≤ a+n) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (p a b : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 7 = ["נותנת", "דמים", "ונוטלתן", "מפני", "שבח", "בית", "אביה"]) ∧
    (shortfall (shortfall p a) b = shortfall p (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.ShmuelFamilyAssetsRecovery
