import VerifiedTalmud.Catalog
/-! 56b:16–18. A true flag marks a division of kids against kids and goats against goats. The speaker, written with an abbreviated title, is taken as Rav Anan. Rav Naḥman never treats the portion as original. -/
namespace Talmud.DividingKidsAgainstGoats
open Catalog

def paragraph16 : List String := ["א\"ר", "ענן", "לא", "שנו", "אלא", "שחלקו", "גדיים", "כנגד", "תיישים", "ותיישים", "כנגד", "גדיים"]
def paragraph17 : List String := ["אבל", "חלקו", "גדיים", "כנגד", "גדיים", "ותיישים", "כנגד", "תיישים", "אומר", "זה", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]
def paragraph18 : List String := ["ורב", "נחמן", "אמר", "אפילו", "חלקו", "גדיים", "כנגד", "גדיים", "ותיישים", "כנגד", "תיישים", "אין", "אומרים", "זה", "הוא", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev shareAnan (likeForLike : Bool) := likeForLike
abbrev shareNahman (likeForLike : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 1).take 3 = ["ענן", "לא", "שנו"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 3 = ["ורב", "נחמן", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 7 = ["אומר", "זה", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]) ∧
    (shareAnan k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 38).take 9 = ["אין", "אומרים", "זה", "הוא", "חלקו", "המגיעו", "משעה", "ראשונה", "לכך"]) ∧
    (shareNahman k = false ∧ (shareAnan k = shareNahman k ↔ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DividingKidsAgainstGoats
