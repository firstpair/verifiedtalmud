import VerifiedTalmud.Catalog
/-! 5b:10. The flags mark that the verse says “above” and that it says it twice. “Above” is written, so the wings were above the heads. Same flags. Only a doubled “above” would mean far above, and it is not written twice. -/
namespace Talmud.WingsAboveTheCherubsHeads
open Catalog

def words : List String := ["ממאי", "דגדפינהו", "עילוי", "רישייהו", "קיימי", "דלמא", "להדי", "רישייהו", "קיימי", "אמר", "רב", "אחא", "בר", "יעקב", "למעלה", "כתיב", "ואימא", "דמידלי", "טובא", "מי", "כתיב", "למעלה", "למעלה"]

abbrev aboveHeads (writtenAbove writtenTwice : Bool) : Bool := writtenAbove
abbrev farAbove (writtenAbove writtenTwice : Bool) : Bool := writtenAbove && writtenTwice

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 11).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 14).take 2 = ["למעלה", "כתיב"]) ∧
    (aboveHeads true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 19).take 4 = ["מי", "כתיב", "למעלה", "למעלה"]) ∧
    (farAbove a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WingsAboveTheCherubsHeads
