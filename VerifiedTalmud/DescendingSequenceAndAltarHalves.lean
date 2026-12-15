import VerifiedTalmud.Catalog
/-! 38a:14–15. Use Rav Yehuda’s demonstration to model relative descent. Choose arbitrary unit spacing with room for all seven drops. Exhibit a family of descending sequences entirely above an arbitrary line. The model illustrates the logical distinction without assigning historical heights. -/
namespace Talmud.DescendingSequenceAndAltarHalves
open Catalog

def paragraph14 : List String := ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה", "ולא", "והתנן", "הזה", "ממנו", "אחת", "למעלה", "ושבע", "למטה"]
def paragraph15 : List String := ["כמצליף", "מאי", "כמצליף", "מחוי", "רב", "יהודה", "כמנגדנא"]

def words : List String := paragraph14 ++ paragraph15
abbrev height (start index : Nat) := start - index

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (s i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 6 = ["הזה", "ממנו", "אחת", "למעלה", "ושבע", "למטה"] ∧
     (words.drop 15).take 7 = ["כמצליף", "מאי", "כמצליף", "מחוי", "רב", "יהודה", "כמנגדנא"]) ∧
    (7 ≤ s → i < 7 → height s (i+1) < height s i) := by
  refine ⟨by decide, ?_⟩
  unfold height; omega

theorem consequence (line i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 7 = ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה"] ∧
     (words.drop 11).take 4 = ["אחת", "למעלה", "ושבע", "למטה"] ∧
     (words.drop 18).take 4 = ["מחוי", "רב", "יהודה", "כמנגדנא"]) ∧
    (i ≤ 7 → line < height (line+8) i) := by
  refine ⟨by decide, ?_⟩
  unfold height; omega

end Talmud.DescendingSequenceAndAltarHalves
