import VerifiedTalmud.Catalog
/-! 6b:1–2. Limit the model to the two explanations here. Illness delays the offering to Sukkot. Rav Ashi reads the festival as Shavuot itself. Assume the naming convention excludes the Shavuot reading. Of these two accounts only the illness explanation remains. -/
namespace Talmud.WhichFestivalForTheOffspring
open Catalog

def paragraph1 : List String := ["שהיה", "חולה", "בעצרת", "רב", "אשי", "אמר", "מאי", "ואכלנו", "ולדה", "שלמים", "בחג", "דקתני", "חג", "השבועות"]
def paragraph2 : List String := ["ואידך", "כל", "היכא", "דתני", "פסח", "תני", "עצרת"]

def words : List String := paragraph1 ++ paragraph2
inductive Festival where | shavuot | sukkot deriving DecidableEq
abbrev compatible (f : Festival) (sick : Bool) := match f with
  | .shavuot => !sick
  | .sukkot => sick

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["שהיה", "חולה", "בעצרת"] ∧
     (words.drop 3).take 3 = ["רב", "אשי", "אמר"] ∧
     (words.drop 12).take 2 = ["חג", "השבועות"]) ∧
    (compatible .sukkot true = true ∧ compatible .shavuot false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 7 = ["ואידך", "כל", "היכא", "דתני", "פסח", "תני", "עצרת"]) ∧
    (compatible .sukkot s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhichFestivalForTheOffspring
