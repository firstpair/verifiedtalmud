import VerifiedTalmud.Catalog
/-! 108b:2. In the proposed defense of Rav the already prohibited piece retains its status even if extraction is possible. This local reading assigns the prohibition to the kid and excludes the milk from this particular derivation. It does not decide other grounds for prohibition. -/
namespace Talmud.TheKidAndThePotInRavsAnswer
open Catalog

def words : List String := ["לעולם", "קסבר", "רב", "אפשר", "לסוחטו", "אסור", "ושאני", "התם", "דאמר", "קרא", "(שמות", "כג,", "יט)", "לא", "תבשל", "גדי", "בחלב", "אמו", "גדי", "אסרה", "תורה", "ולא", "חלב"]

abbrev prohibited (kid _extractable : Bool) := kid

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["קסבר", "רב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["לעולם", "קסבר", "רב", "אפשר", "לסוחטו", "אסור"]) ∧
    (prohibited true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["גדי", "אסרה", "תורה", "ולא", "חלב"]) ∧
    (prohibited false e = false ∧ prohibited true e ≠ prohibited false e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheKidAndThePotInRavsAnswer
