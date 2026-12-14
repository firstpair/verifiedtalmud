import VerifiedTalmud.Catalog
/-! 151a:12. The flags mark a gift made on a sickbed and the giver’s recovery. A sickbed gift lapses on recovery (the continuation), so each illness needed a new transfer. Each illness produced one transfer and each recovery cancelled one; with equal counts none remains. -/
namespace Talmud.OrchardTransferredWhenSick
open Catalog

def words : List String := ["אחתיה", "דרב", "דימי", "בר", "יוסף", "הוה", "לה", "פיסקתא", "דפרדיסא", "כל", "אימת", "דהות", "חלשא", "הוה", "מקניא", "ליה", "ניהליה"]

abbrev giftStands (deathbed recovered : Bool) : Bool := !(deathbed && recovered)
abbrev outstanding (sicknesses recoveries : Nat) : Nat := sicknesses - recoveries

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-yosef» then decide ((words.drop 1).take 4 = ["דרב", "דימי", "בר", "יוסף"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 13).take 4 = ["הוה", "מקניא", "ליה", "ניהליה"]) ∧
    (giftStands d r = false ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 9).take 4 = ["כל", "אימת", "דהות", "חלשא"]) ∧
    (outstanding k k = 0) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding
  omega

end Talmud.OrchardTransferredWhenSick
