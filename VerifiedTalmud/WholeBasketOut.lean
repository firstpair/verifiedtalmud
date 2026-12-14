import VerifiedTalmud.Catalog
/-! 91b:9. Count the contents of the basket in units and compare the amount outside with the whole. A majority short of the whole leaves him exempt. Ḥizkiya’s reply limits the teaching to long bundles. -/
namespace Talmud.WholeBasketOut
open Catalog

def words : List String := ["מיתיבי", "המוציא", "קופת", "הרוכלין", "ונתנה", "על", "אסקופה", "החיצונה", "אע\"פ", "שרוב", "מינין", "בחוץ", "פטור", "עד", "שיוציא", "את", "כל", "הקופה", "קס\"ד", "בצררי", "קשיא", "לחזקיה", "אמר", "לך", "חזקיה", "הכא", "במאי", "עסקינן", "באורנסי"]

def liable (out total : Nat) := out = total

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 21).take 1 = ["לחזקיה"]) else
  false

theorem textualCase (o t : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 12).take 6 = ["פטור", "עד", "שיוציא", "את", "כל", "הקופה"]) ∧
    (liable o t ↔ o = t) := by
  refine ⟨by decide, ?_⟩
  unfold liable
  omega

theorem consequence (o t : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 9).take 3 = ["שרוב", "מינין", "בחוץ"]) ∧
    (t < 2*o → o < t → ¬ liable o t) := by
  refine ⟨by decide, ?_⟩
  unfold liable
  omega

end Talmud.WholeBasketOut
