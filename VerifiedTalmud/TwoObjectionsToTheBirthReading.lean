import VerifiedTalmud.Catalog
/-! 41b:1–2. On Rav Yosef’s account it repeats the first dispute and assigns the blood a route different from that of the birth. Count each objection once. Require distinct content and interpret from there as referring to the place of birth. This test need not settle the underlying dispute. -/
namespace Talmud.TwoObjectionsToTheBirthReading
open Catalog

def paragraph1 : List String := ["ודם", "דרך", "רחם", "ואזדא", "ר'", "שמעון", "לטעמיה", "ורבנן", "לטעמייהו"]
def paragraph2 : List String := ["מתקיף", "לה", "רב", "יוסף", "חדא", "דהיינו", "רישא", "ועוד", "משם", "מקום", "ולד", "משמע"]

def words : List String := paragraph1 ++ paragraph2
abbrev objections (repeats sameRoute : Bool) := repeats.toNat + (!sameRoute).toNat

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ר'", "שמעון"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["ודם", "דרך", "רחם"] ∧
     (words.drop 13).take 8 = ["חדא", "דהיינו", "רישא", "ועוד", "משם", "מקום", "ולד", "משמע"]) ∧
    (objections true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 8 = ["חדא", "דהיינו", "רישא", "ועוד", "משם", "מקום", "ולד", "משמע"]) ∧
    (objections r s = 0 ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.TwoObjectionsToTheBirthReading
