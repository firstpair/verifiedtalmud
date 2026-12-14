import VerifiedTalmud.Catalog
/-! 3b:13. The flag marks Rabbi Meir’s view and the number counts the permitted bundles in the mixture. For him every bundle is burned, however many. The forbidden bundle is nullified in one and two hundred, that is, among two hundred permitted bundles; with fewer all are burned. -/
namespace Talmud.BundlesOfClover
open Catalog

def words : List String := ["דתנן", "מי", "שהיו", "לו", "חבילי", "תלתן", "של", "כלאי", "הכרם", "ידלקו", "נתערבו", "באחרות", "ואחרות", "באחרות", "כולן", "ידלקו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "יעלו", "באחת", "ומאתים"]

abbrev burned (meirView : Bool) (others : Nat) : Bool := meirView || others < 200

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 5 = ["כולן", "ידלקו", "דברי", "רבי", "מאיר"]) ∧
    (burned true 1000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["וחכמים", "אומרים", "יעלו", "באחת", "ומאתים"]) ∧
    (burned false 200 = false ∧ burned false 199 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BundlesOfClover
