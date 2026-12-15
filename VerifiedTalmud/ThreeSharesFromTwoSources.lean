import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 122b:6–7. Count shares by source, without assuming equal acreage. Distinguish Zelophehad and Hepher. Given one ordinary share in the latter estate the count forces one additional share. -/
namespace Talmud.ThreeSharesFromTwoSources
open Catalog

def paragraph6 : List String := ["הא", "נמי", "תנינא", "בנות", "צלפחד", "נטלו", "שלשה", "חלקים", "בנחלה", "חלק", "אביהן", "שהיה", "מיוצאי", "מצרים", "וחלקו", "עם", "אחיו", "בנכסי", "חפר"]
def paragraph7 : List String := ["ועוד", "מאי", "אלא"]

def words : List String := paragraph6 ++ paragraph7
abbrev total (ordinary bonus : Nat) := 1 + ordinary + bonus
abbrev line53 := («zelophehad»,«hepher-father-of-zelophehad»)

def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 4).take 1 = ["צלפחד"]) else
  if p = «hepher-father-of-zelophehad» then decide ((words.drop 18).take 1 = ["חפר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     (words.drop 3).take 6 = ["בנות", "צלפחד", "נטלו", "שלשה", "חלקים", "בנחלה"] ∧
     (words.drop 9).take 5 = ["חלק", "אביהן", "שהיה", "מיוצאי", "מצרים"]) ∧
    (total a b = 3 ↔ a+b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence  :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     (words.drop 14).take 5 = ["וחלקו", "עם", "אחיו", "בנכסי", "חפר"]) ∧
    (line53.1 ≠ line53.2 ∧ total 1 0 < 3 ∧ total 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSharesFromTwoSources
