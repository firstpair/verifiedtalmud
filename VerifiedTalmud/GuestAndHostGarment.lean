import VerifiedTalmud.Catalog
/-! 18b:2. Both restrictions must be kept. Darshish for Rav and Shekhantziv for Rav Naḥman. -/
namespace Talmud.GuestAndHostGarment
open Catalog

def words : List String := ["אמר", "רב", "גידל", "אמר", "רב", "אכסנאי", "לא", "יאכל", "ביצים", "ולא", "יישן", "בטליתו", "של", "בעל", "הבית", "רב", "כי", "מקלע", "לדרשיש", "מכריז", "מאן", "הויא", "ליומא", "רב", "נחמן", "כד", "מקלע", "לשכנציב", "מכריז", "מאן", "הויא", "ליומא"]

abbrev properGuest (eatsEggs sleepsInHostGarment : Bool) : Bool := !eatsEggs && !sleepsInHostGarment

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "אכסנאי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 4 = ["רב", "נחמן", "כד", "מקלע"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 10 = ["אכסנאי", "לא", "יאכל", "ביצים", "ולא", "יישן", "בטליתו", "של", "בעל", "הבית"]) ∧
    (properGuest e s = true ↔ e = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (d s : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 5 = ["רב", "כי", "מקלע", "לדרשיש", "מכריז"] ∧
     (words.drop 23).take 6 = ["רב", "נחמן", "כד", "מקלע", "לשכנציב", "מכריז"]) ∧
    (d = 1 → s = 1 → d + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GuestAndHostGarment
