import VerifiedTalmud.Catalog
/-! 74a:22. Read the question across the folio break. For a priest eating altar portions Ravina explicitly sets the outsider issue aside. The remaining issue is the prohibition concerning items to be burned in their entirety. The two-issue model describes the question before the reply. -/
namespace Talmud.RavinaOnEatingAltarPortions
open Catalog

def words : List String := ["בעי", "רבינא", "כהן", "שאכל", "מן", "האימורין", "מה", "הוא", "לאו", "דזרות"]

def context74bp1 : List String := ["לא", "קא", "מיבעיא", "לי", "כי", "קא", "מבעיא", "לי", "לאו", "דכליל", "תהיה", "מאי"]
inductive Ground where
  | outsider | whollyBurned
  deriving DecidableEq
def openQuestion (g : Ground) := decide (g = .whollyBurned)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["בעי", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 8 = ["כהן", "שאכל", "מן", "האימורין", "מה", "הוא", "לאו", "דזרות"]) ∧
    ((context74bp1.drop 0).take 12 = ["לא", "קא", "מיבעיא", "לי", "כי", "קא", "מבעיא", "לי", "לאו", "דכליל", "תהיה", "מאי"] ∧ (openQuestion .outsider = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Ground) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבינא"]) ∧
    ((context74bp1.drop 0).take 12 = ["לא", "קא", "מיבעיא", "לי", "כי", "קא", "מבעיא", "לי", "לאו", "דכליל", "תהיה", "מאי"] ∧ (openQuestion g = true ↔ g = .whollyBurned)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavinaOnEatingAltarPortions
