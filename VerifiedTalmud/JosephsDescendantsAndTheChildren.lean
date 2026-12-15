import VerifiedTalmud.Catalog
/-! 118a:4–5. For Joseph’s descendants model one share per eligible entrant. With no excluded children the headcount and share count coincide. The gap counts children without a separate allotment. The calculation compares counts and makes no assumption about acreage. -/
namespace Talmud.JosephsDescendantsAndTheChildren
open Catalog

def paragraph4 : List String := ["בשלמא", "למאן", "דאמר", "ליוצאי", "מצרים", "היינו", "דקא", "צווחן", "בני", "יוסף", "דכתיב", "(יהושע", "יז,", "יד)", "וידברו", "בני", "יוסף", "אלא", "למאן", "דאמר", "לבאי", "הארץ", "מאי", "קא", "צווחי", "כולהו", "שקול"]
def paragraph5 : List String := ["משום", "טפלים", "דהוו", "נפישי", "להו"]

def words : List String := paragraph4 ++ paragraph5
abbrev uncovered (eligible children : Nat) := eligible + children - eligible

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «joseph» = true ∧
     (words.drop 20).take 7 = ["לבאי", "הארץ", "מאי", "קא", "צווחי", "כולהו", "שקול"]) ∧
    (uncovered n 0 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold uncovered; omega

theorem consequence (n c : Nat) :
    (inPassage «joseph» = true ∧
     (words.drop 27).take 5 = ["משום", "טפלים", "דהוו", "נפישי", "להו"]) ∧
    (uncovered n c = c ∧ (0 < uncovered n c ↔ 0 < c)) := by
  refine ⟨by decide, ?_⟩
  unfold uncovered; omega

end Talmud.JosephsDescendantsAndTheChildren
