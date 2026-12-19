import VerifiedTalmud.Catalog
/-! 111b:19. In the reply to Rabbi Yoḥanan, assume the whole-city allocations differ by at most one. Reish Lakish’s defense then leaves precisely two assignments. The total is unchanged on exchanging the two tribes, but their contributions cannot be equal. The next page leaves the textual objection unresolved. -/
namespace Talmud.UnspecifiedNinthCity
open Catalog

def words : List String := ["אי", "הכי", "לפרוש", "פרושי"]

def context111bp16 : List String := ["איתמר", "ר'", "יוחנן", "אמר", "חולקין", "עיר", "אחת", "לשני", "שבטים", "ור\"ל", "אמר", "אין", "חולקין", "עיר", "אחת", "לב'", "שבטים", "איתיביה", "ר'", "יוחנן", "לר\"ל", "עד", "שיהו", "מדיחיה", "מאותה", "העיר", "ומאותו", "שבט", "מאי", "לאו", "אע\"ג", "דמדיחיה", "מאותה", "העיר", "אי", "איכא", "מאותו", "שבט", "אין", "אי", "לא", "לא", "ש\"מ", "חולקין", "עיר", "אחת", "לב'", "שבטים"]
def context111bp18 : List String := ["איתיביה", "(יהושע", "כא,", "טז)", "ערים", "תשע", "מאת", "שני", "השבטים", "האלה", "מאי", "לאו", "ארבע", "ופלגא", "מהאי", "וארבע", "ופלגא", "מהאי", "וש\"מ", "חולקין", "עיר", "אחת", "לב'", "שבטים", "לא", "ארבעה", "מהאי", "וחמש", "מהאי"]
def context112ap1 : List String := ["קשיא"]
def wholeAllocation (a b : Nat) := a + b = 9 ∧ a ≤ b + 1 ∧ b ≤ a + 1
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context111bp16.drop 1).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context111bp16.drop 9).take 2 = ["ור\"ל", "אמר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["אי", "הכי", "לפרוש", "פרושי"]) ∧
    (((context111bp18.drop 24).take 5 = ["לא", "ארבעה", "מהאי", "וחמש", "מהאי"] ∧ (context112ap1.drop 0).take 1 = ["קשיא"]) ∧ (wholeAllocation a b ↔ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold wholeAllocation
  omega

theorem consequence (a b : Nat) (h : wholeAllocation a b) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 2 = ["לפרוש", "פרושי"]) ∧
    (((context111bp18.drop 24).take 5 = ["לא", "ארבעה", "מהאי", "וחמש", "מהאי"] ∧ (context112ap1.drop 0).take 1 = ["קשיא"]) ∧ (wholeAllocation b a ∧ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold wholeAllocation at *
  omega

end Talmud.UnspecifiedNinthCity
