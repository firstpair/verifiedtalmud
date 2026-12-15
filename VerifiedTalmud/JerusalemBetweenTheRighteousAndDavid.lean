import VerifiedTalmud.Catalog
/-! 17b:19–20. Represent the aligned explanation by a strict order on blessing positions, with the righteous before rebuilding and the Davidic blessing after it. Read David in the passage’s dynastic sense. Assume the outer two positions are exactly two apart. -/
namespace Talmud.JerusalemBetweenTheRighteousAndDavid
open Catalog

def paragraph19 : List String := ["והיכן", "מתרוממת", "קרנם", "בירושלים", "שנאמר", "(תהלים", "קכב,", "ו)", "שאלו", "שלום", "ירושלם", "ישליו", "אוהביך"]
def paragraph20 : List String := ["וכיון", "שנבנית", "ירושלים", "בא", "דוד", "שנאמר"]

def words : List String := paragraph19 ++ paragraph20
abbrev blessingOrder (r j d : Nat) := r < j ∧ j < d

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 17).take 1 = ["דוד"]) else
  false

theorem textualCase (r j d : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 0).take 4 = ["והיכן", "מתרוממת", "קרנם", "בירושלים"] ∧
     (words.drop 8).take 5 = ["שאלו", "שלום", "ירושלם", "ישליו", "אוהביך"]) ∧
    (blessingOrder r j d → r + 2 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold blessingOrder; omega

theorem consequence (r j : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 13).take 5 = ["וכיון", "שנבנית", "ירושלים", "בא", "דוד"]) ∧
    (blessingOrder r j (r+2) ↔ j = r+1) := by
  refine ⟨by decide, ?_⟩
  unfold blessingOrder; omega

end Talmud.JerusalemBetweenTheRighteousAndDavid
