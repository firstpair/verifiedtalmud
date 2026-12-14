import VerifiedTalmud.Catalog
/-! 18a:9–10. Rava allows one sale for each theft. Abaye counts victims and not thefts, after objecting that the verse’s wording covers many thefts. -/
namespace Talmud.SoldOnceOrTwice
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "בגניבה", "אחת", "כאן", "בשתי", "גניבות"]
def paragraph10 : List String := ["א\"ל", "אביי", "בגניבתו", "טובא", "משמע", "אלא", "אמר", "אביי", "לא", "קשיא", "כאן", "באדם", "אחד", "כאן", "בשני", "בני", "אדם"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["כאן", "בגניבה", "אחת", "כאן", "בשתי", "גניבות"]) ∧
    (t = 1 → s ≤ t → s ≤ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 7 = ["כאן", "באדם", "אחד", "כאן", "בשני", "בני", "אדם"]) ∧
    (v = 2 → s ≤ v → s ≤ 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SoldOnceOrTwice
