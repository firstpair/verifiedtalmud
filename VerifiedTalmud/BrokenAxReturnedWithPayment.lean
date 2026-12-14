import VerifiedTalmud.Catalog
/-! 97a:1–2. The flags mark Rav’s silence and a later ruling of the halakha. Silence alone settles nothing; the Gemara’s ruling follows. He returns the broken tool and pays the rest of its former value. The halakha follows Rav Kahana and Rav Asi; plain Rav Kahana is left unnamed, as the catalog does not yet separate the Rav Kahanas. -/
namespace Talmud.BrokenAxReturnedWithPayment
open Catalog

def paragraph1 : List String := ["דינא", "הכי", "ושתיק", "רב"]
def paragraph2 : List String := ["והלכתא", "כרב", "כהנא", "ורב", "אסי", "דמהדר", "ליה", "תבריה", "וממליא", "ליה", "דמי", "מנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved (ravSilent laterRuling : Bool) : Bool := !ravSilent || laterRuling
abbrev payment (whole broken : Nat) : Nat := whole - broken

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["ושתיק", "רב"]) else
  if p = «rav-assi» then decide ((words.drop 7).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 4 = ["דינא", "הכי", "ושתיק", "רב"]) ∧
    (resolved s l = false ↔ s = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (w b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 9).take 5 = ["דמהדר", "ליה", "תבריה", "וממליא", "ליה"]) ∧
    (b ≤ w → payment w b + b = w) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

end Talmud.BrokenAxReturnedWithPayment
