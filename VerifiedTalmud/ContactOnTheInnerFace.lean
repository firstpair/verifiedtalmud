import VerifiedTalmud.Catalog
/-! 124b:14–15. Fix possible contact on the inner face and no contact on the outer face. Compare the two proposals in the question. Restrict the comparison to otherwise qualifying cases like the hide and sealed bone. Leave the question open. -/
namespace Talmud.ContactOnTheInnerFace
open Catalog

def paragraph14 : List String := ["אית", "ליה", "לר'", "ישמעאל", "את", "שבא", "לכלל", "מגע", "בא", "לכלל", "משא", "לא", "בא", "לכלל", "מגע", "לא", "בא", "לכלל", "משא", "והכא", "היינו", "טעמא", "משום", "דבא", "לכלל", "מגע", "מלפניו"]
def paragraph15 : List String := ["או", "דלמא", "לית", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev carrying (requiresContact inside outside : Bool) := !requiresContact || inside || outside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 11 = ["אית", "ליה", "לר'", "ישמעאל", "את", "שבא", "לכלל", "מגע", "בא", "לכלל", "משא"] ∧
     (words.drop 22).take 5 = ["משום", "דבא", "לכלל", "מגע", "מלפניו"]) ∧
    (carrying r true false = true ∧ carrying r true false = carrying (!r) true false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 8 = ["לא", "בא", "לכלל", "מגע", "לא", "בא", "לכלל", "משא"] ∧
     (words.drop 27).take 4 = ["או", "דלמא", "לית", "ליה"]) ∧
    (carrying true i o ≠ carrying false i o ↔ i = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.ContactOnTheInnerFace
