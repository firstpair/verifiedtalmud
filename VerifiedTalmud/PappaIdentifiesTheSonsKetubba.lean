import VerifiedTalmud.Catalog
/-! 91a:4. Rav Pappa identifies the sons’ supplementary payment. The model holds their ordinary share fixed. Neither set receives the supplement. The two shares are inputs, with no ruling here on how ordinary inheritance is divided. -/
namespace Talmud.PappaIdentifiesTheSonsKetubba
open Catalog

def words : List String := ["ואין", "יורשיו", "של", "זה", "ויורשיו", "של", "זה", "יורשין", "כתובתה", "וכו':", "כתובה", "מאי", "עבידתה", "אמר", "רב", "פפא", "כתובת", "בנין", "דיכרין"]

abbrev explainer : Person := «rav-pappa»
abbrev inheritance (share supplement : Nat) (eligible : Bool) := share + if eligible then supplement else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 6 = ["אמר", "רב", "פפא", "כתובת", "בנין", "דיכרין"]) ∧
    (explainer = «rav-pappa» ∧ inheritance 10 5 true = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 9 = ["ואין", "יורשיו", "של", "זה", "ויורשיו", "של", "זה", "יורשין", "כתובתה"]) ∧
    (inheritance a k false = a ∧ inheritance b k false = b) := by
  refine ⟨by decide, ?_⟩
  simp [inheritance]

end Talmud.PappaIdentifiesTheSonsKetubba
