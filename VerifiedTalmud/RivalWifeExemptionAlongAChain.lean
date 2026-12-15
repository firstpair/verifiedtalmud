import VerifiedTalmud.Catalog
/-! 13a:3–4. Illustrate Rav Yehuda’s inclusive reading with a rival and her rival, starting from a forbidden relative. Assume every link is a qualifying rival-wife relation. Induct on the number of substitutions. -/
namespace Talmud.RivalWifeExemptionAlongAChain
open Catalog

def paragraph3 : List String := ["כיצד", "פוטרות", "צרותיהן", "וכו':", "מנהני", "מילי", "אמר", "רב", "יהודה", "דאמר", "קרא", "(ויקרא", "יח,", "יח)", "לצרור", "התורה", "ריבתה", "צרות", "הרבה"]
def paragraph4 : List String := ["רב", "אשי", "אמר", "סברא", "היא", "צרה", "מ\"ט", "אסירא", "דבמקום", "ערוה", "קיימא", "צרת", "צרה", "נמי", "במקום", "ערוה", "קיימא:"]

def words : List String := paragraph3 ++ paragraph4
def standsInPlace (initial : Bool) : Nat → Bool
  | 0 => initial
  | n+1 => standsInPlace initial n

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["אמר", "רב", "יהודה", "דאמר", "קרא"] ∧
     (words.drop 14).take 5 = ["לצרור", "התורה", "ריבתה", "צרות", "הרבה"]) ∧
    (standsInPlace true 1 ∧ standsInPlace true 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 5 = ["רב", "אשי", "אמר", "סברא", "היא"] ∧
     (words.drop 30).take 6 = ["צרת", "צרה", "נמי", "במקום", "ערוה", "קיימא:"]) ∧
    (standsInPlace b n = b) := by
  refine ⟨by decide, ?_⟩
  induction n with
    | zero => rfl
    | succ n ih => exact ih

end Talmud.RivalWifeExemptionAlongAChain
