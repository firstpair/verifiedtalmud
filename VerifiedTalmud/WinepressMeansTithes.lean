import VerifiedTalmud.Catalog
/-! 99b:1–2. The flags mark the clause referring to the Sabbath and its referring to tithes. Only a Sabbath reading supplies the proof. They read the clause as about tithes, which removes the proof whatever else is assumed. -/
namespace Talmud.WinepressMeansTithes
open Catalog

def paragraph1 : List String := ["וכן", "בגת"]
def paragraph2 : List String := ["ורבא", "אמר", "לענין", "מעשר", "וכן", "אמר", "רב", "ששת", "וכן", "בגת", "לענין", "מעשר"]

def words : List String := paragraph1 ++ paragraph2
abbrev shabbatProof (refersToShabbat refersToTithes : Bool) : Bool := refersToShabbat && !refersToTithes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["ורבא", "אמר", "לענין"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 4 = ["וכן", "אמר", "רב", "ששת"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 2 = ["וכן", "בגת"]) ∧
    (shabbatProof s r = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 4 = ["וכן", "בגת", "לענין", "מעשר"]) ∧
    (shabbatProof s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WinepressMeansTithes
