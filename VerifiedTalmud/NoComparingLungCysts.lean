import VerifiedTalmud.Catalog
/-! 46b:11–12. The flags say comparison is allowed and that a second cyst, tested, bursts in the same way. Ameimar in the name of Rava forbids the comparison, so it never proves that the perforation came after slaughter. Rava says such lobes are not checked; only lobes out of their order, as adhering lobes in order are their natural growth. -/
namespace Talmud.NoComparingLungCysts
open Catalog

def paragraph11 : List String := ["אמר", "אמימר", "משמיה", "דרבא", "אין", "מקיפין", "בבועי"]
def paragraph12 : List String := ["ואמר", "רבא", "הני", "תרתי", "אוני", "דסריכן", "להדדי", "לית", "להו", "בדיקה", "ולא", "אמרן", "אלא", "שלא", "כסדרן", "אבל", "כסדרן", "היינו", "רביתייהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev provenAfterSlaughter (comparisonAllowed similarBurst : Bool) : Bool := comparisonAllowed && similarBurst
abbrev kosherAdhesion (adhering inOrder : Bool) : Bool := !adhering || inOrder

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 3 = ["אמר", "אמימר", "משמיה"]) else
  if p = «rava» then decide ((words.drop 2).take 3 = ["משמיה", "דרבא", "אין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["אין", "מקיפין", "בבועי"]) ∧
    (provenAfterSlaughter false s = false ∧ provenAfterSlaughter true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 9 = ["ולא", "אמרן", "אלא", "שלא", "כסדרן", "אבל", "כסדרן", "היינו", "רביתייהו"]) ∧
    (kosherAdhesion true false = false ∧ kosherAdhesion true true = true ∧ kosherAdhesion false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NoComparingLungCysts
