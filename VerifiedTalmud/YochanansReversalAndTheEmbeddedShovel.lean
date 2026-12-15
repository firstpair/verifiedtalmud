import VerifiedTalmud.Catalog
/-! 10a:5–6. Use true for leniency and record Shammai first in the proposed reversal. Test the proposed restriction on Shammai’s permission in the slaughter case, holding other conditions fixed. -/
namespace Talmud.YochanansReversalAndTheEmbeddedShovel
open Catalog

def paragraph5 : List String := ["אלמא", "גבי", "שמחת", "יום", "טוב", "בית", "שמאי", "לחומרא", "ובית", "הלל", "לקולא", "ורמינהי", "השוחט", "חיה", "ועוף", "ביום", "טוב", "וכולי", "אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]
def paragraph6 : List String := ["ממאי", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמרי", "בית", "שמאי", "התם", "אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא", "אי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "דחזי", "למזגא", "עלויה", "אבל", "התם", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev swap (shammai hillel : Bool) := (hillel, shammai)
abbrev localPermission (embedded otherwiseReady : Bool) := embedded && otherwiseReady

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["בית", "שמאי", "לחומרא", "ובית", "הלל", "לקולא"] ∧
     (words.drop 18).take 5 = ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]) ∧
    (swap false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 11 = ["אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"]) ∧
    (localPermission true true = true ∧ localPermission false true = false ∧ localPermission true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochanansReversalAndTheEmbeddedShovel
