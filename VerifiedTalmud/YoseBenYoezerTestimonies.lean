import VerifiedTalmud.Catalog
/-! 37a:13–14. Two testimonies use the word pure and one the word impure. Each flag is one side’s ruling on the long-headed kind. -/
namespace Talmud.YoseBenYoezerTestimonies
open Catalog

def paragraph13 : List String := ["גופא", "העיד", "יוסי", "בן", "יועזר", "איש", "צרידה", "על", "אייל", "קמצא", "דכן", "ועל", "משקה", "בי", "מטבחיא", "דכן", "ועל", "דיקרב", "למיתא", "מסאב", "וקרו", "ליה", "יוסף", "שריא", "מאי", "אייל", "קמצא", "רב", "פפא", "אמר", "שושיבא", "ורב", "חייא", "בר", "אמי", "משמיה", "דעולא", "אמר", "סוסביל"]
def paragraph14 : List String := ["רב", "פפא", "אמר", "שושיבא", "וקמיפלגי", "בראשו", "ארוך", "מר", "סבר", "ראשו", "ארוך", "אסור", "ומר", "סבר", "ראשו", "ארוך", "מותר", "רב", "חייא", "בר", "אמי", "משמיה", "דעולא", "אמר"]

def words : List String := paragraph13 ++ paragraph14
abbrev permitted (longHeadOk : Bool) := longHeadOk

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 2).take 3 = ["יוסי", "בן", "יועזר"]) else
  if p = «rav-pappa» then decide ((words.drop 28).take 1 = ["פפא"]) else
  if p = «ulla» then decide ((words.drop 36).take 1 = ["דעולא"]) else
  false

theorem textualCase (c s : Nat) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 16).take 4 = ["ועל", "דיקרב", "למיתא", "מסאב"]) ∧
    (c = 2 → s = 1 → c + s = 3 ∧ s < c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 46).take 10 = ["מר", "סבר", "ראשו", "ארוך", "אסור", "ומר", "סבר", "ראשו", "ארוך", "מותר"]) ∧
    (permitted a ≠ permitted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YoseBenYoezerTestimonies
