import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:6. Code incisive and raising difficulties as one, deliberate and reaching conclusions as two. The dilemma which of the two is preferable remains unresolved; the model only records their traits. -/
namespace Talmud.SharpOrDeliberate
open Catalog

def words : List String := ["איבעיא", "להו", "רבי", "זירא", "ורבה", "בר", "רב", "מתנה", "הי", "מנייהו", "עדיף", "רבי", "זירא", "חריף", "ומקשה", "ורבה", "בר", "רב", "מתנה", "מתון", "ומסיק", "מאי", "תיקו:"]

abbrev trait (p : Person) : Nat := if p = «rav-zera» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 3 = ["רבי", "זירא", "ורבה"]) else
  if p = «rabbah-b-rav-mattana» then decide ((words.drop 4).take 5 = ["ורבה", "בר", "רב", "מתנה", "הי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-rav-mattana» = true ∧
     (words.drop 11).take 4 = ["רבי", "זירא", "חריף", "ומקשה"]) ∧
    (trait «rav-zera» = 1 ∧ trait «rabbah-b-rav-mattana» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-rav-mattana» = true ∧
     (words.drop 19).take 4 = ["מתון", "ומסיק", "מאי", "תיקו:"]) ∧
    (∀ p : Person, trait p = 1 → p = «rav-zera») := by
  refine ⟨by decide, ?_⟩
  intro p h
  unfold trait at h
  split at h <;> first | assumption | omega

end Talmud.SharpOrDeliberate
