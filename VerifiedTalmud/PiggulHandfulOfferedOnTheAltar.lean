import VerifiedTalmud.Catalog
/-! 3b:13–15. The first flag marks a piggul handful, the second that it was brought onto the altar. Its piggul status leaves it, so it is not taken down; Rav Ashi raises this to Rava. The first flag marks improper intent at the removal of the handful, the second that the rest of the service was done. Ulla meant a prohibition that leads to piggul, not full piggul at removal alone. -/
namespace Talmud.PiggulHandfulOfferedOnTheAltar
open Catalog

def paragraph13 : List String := ["אמר", "ליה", "רב", "אשי", "לרבא", "והא", "אמר", "עולא", "קומץ", "פיגול", "שהעלו", "לגבי", "מזבח", "פקע", "פיגולו", "ממנו"]
def paragraph14 : List String := ["וקמיצה", "היינו", "שחיטה"]
def paragraph15 : List String := ["אמר", "ליה", "איסורא", "דמייתי", "לידי", "פיגול"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev piggulLeaves (piggul broughtUp : Bool) : Bool := piggul && broughtUp
abbrev fullPiggul (intentAtRemoval serviceCompleted : Bool) : Bool := intentAtRemoval && serviceCompleted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 3 = ["רב", "אשי", "לרבא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["לרבא", "והא"]) else
  if p = «ulla» then decide ((words.drop 6).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 8).take 8 = ["קומץ", "פיגול", "שהעלו", "לגבי", "מזבח", "פקע", "פיגולו", "ממנו"]) ∧
    (piggulLeaves true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 21).take 4 = ["איסורא", "דמייתי", "לידי", "פיגול"]) ∧
    (fullPiggul true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulHandfulOfferedOnTheAltar
