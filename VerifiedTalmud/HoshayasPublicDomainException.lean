import VerifiedTalmud.Catalog
/-! 5b:11. Fix an uncertain item capable of being questioned. Restrict the private-domain comparison to that case. In the public domain vary only the capacity to answer. -/
namespace Talmud.HoshayasPublicDomainException
open Catalog

def words : List String := ["בר", "מיניה", "דההיא", "דתני", "רב", "הושעיא", "ברשות", "היחיד", "ספקו", "טמא", "ברשות", "הרבים", "טהור"]

abbrev deemedImpure (privatePlace : Bool) (answerable : Bool) := privatePlace && answerable

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 4).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 3).take 10 = ["דתני", "רב", "הושעיא", "ברשות", "היחיד", "ספקו", "טמא", "ברשות", "הרבים", "טהור"]) ∧
    (deemedImpure true true = true ∧ deemedImpure false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 3 = ["בר", "מיניה", "דההיא"] ∧
     (words.drop 10).take 3 = ["ברשות", "הרבים", "טהור"]) ∧
    (deemedImpure false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HoshayasPublicDomainException
