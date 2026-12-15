import VerifiedTalmud.Catalog
/-! 18b:5–6. The flags mark that the ruling follows Rabbi Shimon and that the act is levirate marriage rather than ḥalitza. On the first reading she performs ḥalitza and may not be taken in levirate marriage. Rabbi Shimon allows levirate marriage or ḥalitza with whichever wife he wishes, so on his view either act is permitted. ר"ש in the mishna is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.SecondWifeAfterTheBrothersBirth
open Catalog

def paragraph5 : List String := ["מתני׳", "שני", "אחים", "ומת", "אחד", "מהן", "ויבם", "השני", "את", "אשת", "אחיו", "ואח\"כ", "נולד", "להן", "אח", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "והשניה", "משום", "צרתה", "עשה", "בה", "מאמר", "ומת", "השניה", "חולצת", "ולא", "מתייבמת"]
def paragraph6 : List String := ["ר\"ש", "אומר", "מייבם", "לאיזו", "מהן", "שירצה", "או", "חולץ", "לאיזו", "מהן", "שירצה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev permittedYibbum (shimonView yibbum : Bool) : Bool := shimonView || !yibbum

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 3 = ["חולצת", "ולא", "מתייבמת"]) ∧
    (permittedYibbum false y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 4 = ["מייבם", "לאיזו", "מהן", "שירצה"]) ∧
    (permittedYibbum true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SecondWifeAfterTheBrothersBirth
