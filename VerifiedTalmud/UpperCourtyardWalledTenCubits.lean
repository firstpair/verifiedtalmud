import VerifiedTalmud.Catalog
/-! 93b:4. The first flag marks an upper courtyard walled on both sides of the low section, the second walls high enough. Then the upper courtyard is permitted. רבה בר עולא is taken as rava-bar-ulla, whose catalog entry carries this spelling. The number is the ten cubits he gives. -/
namespace Talmud.UpperCourtyardWalledTenCubits
open Catalog

def words : List String := ["אמר", "רבה", "בר", "עולא", "כגון", "שהיתה", "עליונה", "מגופפת", "עד", "עשר", "אמות"]

abbrev upperPermitted (walledBothSides tallEnough : Bool) : Bool := walledBothSides && tallEnough
abbrev wallSpan (cubits extra : Nat) : Nat := cubits + extra

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((words.drop 1).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 4).take 4 = ["כגון", "שהיתה", "עליונה", "מגופפת"]) ∧
    (upperPermitted true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Nat) :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 8).take 3 = ["עד", "עשר", "אמות"]) ∧
    (wallSpan 10 0 = 10 ∧ wallSpan 10 e = 10 + e) := by
  refine ⟨by decide, ?_⟩
  unfold wallSpan
  omega

end Talmud.UpperCourtyardWalledTenCubits
