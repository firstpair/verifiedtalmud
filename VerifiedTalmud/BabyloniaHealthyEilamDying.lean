import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71b:12. The flags mark being sick and being moribund. Most of the sick live; most of the moribund die. Media is “sick” and Eilam “moribund” with respect to lineage. Count Babylonia, Meishan, Media and Eilam once each. -/
namespace Talmud.BabyloniaHealthyEilamDying
open Catalog

def words : List String := ["א\"ר", "פפא", "סבא", "משמיה", "דרב", "בבל", "בריאה", "מישון", "מיתה", "מדי", "חולה", "עילם", "גוססת", "ומה", "בין", "חולין", "לגוססין", "רוב", "חולין", "לחיים", "רוב", "גוססים", "למיתה"]

abbrev mostRecover (sick moribund : Bool) := sick && !moribund
abbrev lands (b m d e : Nat) : Nat := b + m + d + e

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-sava» then decide ((words.drop 1).take 3 = ["פפא", "סבא", "משמיה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["משמיה", "דרב", "בבל"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav-pappa-sava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 6 = ["רוב", "חולין", "לחיים", "רוב", "גוססים", "למיתה"]) ∧
    (mostRecover s m = true ↔ s = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (b m d e : Nat) :
    (inPassage «rav-pappa-sava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["בבל", "בריאה", "מישון", "מיתה", "מדי", "חולה", "עילם", "גוססת"]) ∧
    (b = 1 → m = 1 → d = 1 → e = 1 → lands b m d e = 4) := by
  refine ⟨by decide, ?_⟩
  unfold lands
  omega

end Talmud.BabyloniaHealthyEilamDying
