import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 118a:18. The flags mark that he cites a verse and that the verse describes a tribal boundary. His proof is scriptural only if both hold; the verse itself follows on 118b. The flags mark that the boundary verse describes the portion of the children of Joseph and that Shiloh lies inside it, as the English explains. Shiloh is in Joseph’s portion only if both hold. -/
namespace Talmud.AvdimiBarHasaOnShilohsBoundary
open Catalog

def words : List String := ["רבי", "אבדימי", "בר", "חסא", "אמר", "אמר", "קרא"]

abbrev fromVerse (citesVerse namesBoundary : Bool) : Bool := citesVerse && namesBoundary
abbrev shilohInJoseph (boundary inPortion : Bool) : Bool := boundary && inPortion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avdimi-b-hasa» then decide ((words.drop 1).take 3 = ["אבדימי", "בר", "חסא"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-avdimi-b-hasa» = true ∧
     (words.drop 5).take 2 = ["אמר", "קרא"]) ∧
    (fromVerse c b = true ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (b p : Bool) :
    (inPassage «rabbi-avdimi-b-hasa» = true ∧
     (words.drop 0).take 5 = ["רבי", "אבדימי", "בר", "חסא", "אמר"]) ∧
    (shilohInJoseph b p = true ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.AvdimiBarHasaOnShilohsBoundary
