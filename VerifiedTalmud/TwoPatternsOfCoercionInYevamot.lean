import VerifiedTalmud.Catalog
/-! 54a:2. The pair records coercion of the man and the woman respectively. Hold his initial intention toward his wife fixed. Within these examples only, external force on both explains the additional coordinate. -/
namespace Talmud.TwoPatternsOfCoercionInYevamot
open Catalog

def words : List String := ["אלא", "כגון", "שנתכוון", "לאשתו", "ותקפתו", "יבמתו", "ובא", "עליה", "שניהם", "אנוסים", "דבי", "רבי", "חייא", "היכי", "דמי", "כגון", "שנתכוון", "לאשתו", "ותקפוהו", "עובדי", "כוכבים", "ודבקום", "זה", "בזה", "ובא", "עליה"]

abbrev forced1280 (byHer outsiders : Bool) := (byHer || outsiders, outsiders)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 6 = ["שנתכוון", "לאשתו", "ותקפתו", "יבמתו", "ובא", "עליה"]) ∧
    (forced1280 true false = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h e : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 5 = ["שניהם", "אנוסים", "דבי", "רבי", "חייא"] ∧
     (words.drop 18).take 6 = ["ותקפוהו", "עובדי", "כוכבים", "ודבקום", "זה", "בזה"]) ∧
    (forced1280 h e = (true, true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.TwoPatternsOfCoercionInYevamot
