import VerifiedTalmud.Catalog
/-! 30b:6. The flags mark that he acquired the teruma before becoming liable to death at the hands of Heaven and that the teruma was his own. When another pours liquid teruma into his mouth, acquisition and liability come together, so he does not pay. Rav Ashi sets the case in a non-priest who ate teruma of his own, so there is no one to pay; only teruma of another, acquired before the liability, would be paid for. -/
namespace Talmud.TerumaPouredIntoHisMouth
open Catalog

def words : List String := ["רב", "פפא", "אמר", "כגון", "שתחב", "לו", "חבירו", "משקין", "של", "תרומה", "לתוך", "פיו", "רב", "אשי", "אמר", "בזר", "שאכל", "תרומה", "משלו"]

abbrev paysForTeruma (acquiredBeforeLiable ownTeruma : Bool) : Bool := acquiredBeforeLiable && !ownTeruma

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 9 = ["כגון", "שתחב", "לו", "חבירו", "משקין", "של", "תרומה", "לתוך", "פיו"]) ∧
    (paysForTeruma false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 4 = ["בזר", "שאכל", "תרומה", "משלו"]) ∧
    (paysForTeruma a true = false ∧ paysForTeruma true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TerumaPouredIntoHisMouth
