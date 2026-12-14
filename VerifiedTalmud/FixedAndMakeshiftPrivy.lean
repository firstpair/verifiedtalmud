import VerifiedTalmud.Catalog
/-! 23b:9–11. Give each place a degree of severity. If the fixed privy is within the limit and the makeshift one is no more severe, it too is within the limit. The span opens by recording that the statement of Rava in the name of Rav Sheshet is refuted. The first flag marks drops of urine, which occur there, and the second marks phylacteries held in the hand. -/
namespace Talmud.FixedAndMakeshiftPrivy
open Catalog

def paragraph9 : List String := ["אלא", "לאו", "תפילין", "ותיובתא", "דרבא", "אמר", "רב", "ששת", "תיובתא"]
def paragraph10 : List String := ["מכל", "מקום", "קשיא", "השתא", "בית", "הכסא", "קבוע", "שרי", "בית", "הכסא", "עראי", "לא", "כל", "שכן"]
def paragraph11 : List String := ["הכי", "קאמר", "בית", "הכסא", "קבוע", "דליכא", "ניצוצות", "שרי", "בית", "הכסא", "עראי", "דאיכא", "ניצוצות", "אסרי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev allowed (severity limit : Nat) : Prop := severity ≤ limit
abbrev mayHold (drops inHand : Bool) := !(drops && inHand)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["ותיובתא", "דרבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["רב", "ששת", "תיובתא"]) else
  false

theorem textualCase (f l m : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 10 = ["בית", "הכסא", "קבוע", "שרי", "בית", "הכסא", "עראי", "לא", "כל", "שכן"]) ∧
    (allowed f l → m ≤ f → allowed m l) := by
  refine ⟨by decide, ?_⟩
  unfold allowed
  omega

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 6 = ["בית", "הכסא", "עראי", "דאיכא", "ניצוצות", "אסרי"]) ∧
    (mayHold d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FixedAndMakeshiftPrivy
