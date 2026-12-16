import VerifiedTalmud.Catalog
/-! 70b:16. Rabbi Ḥama bar Ḥanina’s statement continues on 71a. The model assigns earlier ranks to earlier purification. Either relative order is compatible with the priority asserted on 71a. -/
namespace Talmud.TheFirstTribeInTheRefining
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "בר", "חנינא", "כשהקדוש", "ברוך", "הוא"]

abbrev order191 (levi other : Nat) := levi < other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "בר", "חנינא"]) else
  false

theorem textualCase (l a : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "חמא", "בר", "חנינא", "כשהקדוש", "ברוך", "הוא"]) ∧
    (order191 l a → ¬ a < l) := by
  refine ⟨by decide, ?_⟩
  unfold order191
  omega

theorem consequence (l : Nat) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "חמא", "בר", "חנינא", "כשהקדוש", "ברוך", "הוא"]) ∧
    ((order191 l (l+1) ∧ order191 l (l+2) ∧ l+1 < l+2) ∧ (order191 l (l+2) ∧ order191 l (l+1) ∧ l+2 > l+1)) := by
  refine ⟨by decide, ?_⟩
  unfold order191
  omega

end Talmud.TheFirstTribeInTheRefining
