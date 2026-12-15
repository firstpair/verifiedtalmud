import VerifiedTalmud.Catalog
/-! 69a:16–17. Yes: non-sacred birds are ordinarily slaughtered outside; the difficulty is only with sacrificial ones. The flags mark a sacrificial bird and slaughter outside. If the slaughter outside makes him liable to karet, it does not purify the bird from carcass status. -/
namespace Talmud.KaretDoesNotPurifyTheCarcass
open Catalog

def paragraph16 : List String := ["בשלמא", "חולין", "לא", "שוו", "בפנים", "כבחוץ", "אלא", "קדשים", "אידי", "ואידי", "פסולין", "נינהו"]
def paragraph17 : List String := ["אמר", "רבא", "אם", "הועילה", "לו", "שחיטת", "חוץ", "לחייבו", "כרת", "לא", "תועיל", "לו", "לטהרה", "מידי", "נבילה"]

def words : List String := paragraph16 ++ paragraph17
abbrev purifies (sacrificial outside : Bool) : Bool := !(sacrificial && outside)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["בשלמא", "חולין", "לא", "שוו", "בפנים", "כבחוץ"]) ∧
    (purifies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 13 = ["אם", "הועילה", "לו", "שחיטת", "חוץ", "לחייבו", "כרת", "לא", "תועיל", "לו", "לטהרה", "מידי", "נבילה"]) ∧
    (purifies s o = false ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.KaretDoesNotPurifyTheCarcass
