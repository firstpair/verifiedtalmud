import VerifiedTalmud.Catalog
/-! 80a:11. A true flag selects Rav Yehuda’s account, on which the Sages did not decide between domesticated and wild. Rav Naḥman identifies it as the wild ram. -/
namespace Talmud.KoyUndecidedOrRam
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "כוי", "בריה", "בפני", "עצמה", "היא", "ולא", "הכריעו", "בה", "חכמים", "אם", "מין", "בהמה", "היא", "אם", "מין", "חיה", "היא", "רב", "נחמן", "אמר", "כוי", "זה", "איל", "הבר"]

abbrev decided (yehuda : Bool) := !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 3 = ["רב", "נחמן", "אמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 4 = ["ולא", "הכריעו", "בה", "חכמים"]) ∧
    (decided y = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 4 = ["כוי", "זה", "איל", "הבר"]) ∧
    (decided a ≠ decided b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KoyUndecidedOrRam
