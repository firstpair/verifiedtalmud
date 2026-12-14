import VerifiedTalmud.Catalog
/-! 114a:22–23. The flags mark that the owner’s despair is known and that we follow Ulla, who says all agree the holder then acquires. With both, the mishna is the view of all. The flags mark that the despair is known and that we follow Rabba. For Rabba the case is disputed even when despair is known; without knowledge it is disputed for everyone. -/
namespace Talmud.KnownDespairUllaAndRabba
open Catalog

def paragraph22 : List String := ["בשלמא", "לעולא", "דאמר", "בידוע", "קני", "הכא", "נמי", "בידוע", "ודברי", "הכל"]
def paragraph23 : List String := ["אלא", "לרבה", "דאמר", "בידוע", "נמי", "מחלוקת", "הא", "מני", "לא", "רבנן", "ולא", "ר\"ש", "בלסטים", "מזויין", "ור\"ש", "היא"]

def words : List String := paragraph22 ++ paragraph23
abbrev agreedAcquired (known ullaView : Bool) : Bool := known && ullaView
abbrev inDispute (known rabbaView : Bool) : Bool := !known || rabbaView

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["לעולא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["לרבה"]) else
  false

theorem textualCase (k u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 7 = ["בידוע", "קני", "הכא", "נמי", "בידוע", "ודברי", "הכל"]) ∧
    (agreedAcquired k u = true ↔ k = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases u <;> decide

theorem consequence (k r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 3 = ["בידוע", "נמי", "מחלוקת"]) ∧
    (inDispute k r = true ↔ k = false ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.KnownDespairUllaAndRabba
