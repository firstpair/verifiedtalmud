import VerifiedTalmud.Catalog
/-! 102b:16–17, 102b:18. Model a personal undertaking in the first opinion. A pan-only test misses exactly the matched-pan, changed-grouping case. Distinguish fulfilling the vow from acceptance of the separate gift. The opposite counterexample shows why both clauses occur. The ensuing baraita also records Rabbi Shimon disputing nonfulfillment. The conjunction models the first position only. -/
namespace Talmud.TwoIndependentChangesToAVow
open Catalog

def paragraph16 : List String := ["גמ׳", "וצריכא", "דאי"]
def paragraph17 : List String := ["אשמעינן", "הך", "קמייתא", "משום", "דאמר", "במחבת", "וקא", "מייתי", "במרחשת", "אבל", "הכא", "דאידי", "ואידי", "במחבת", "ואידי", "ואידי", "במרחשת", "אימא", "ידי", "נדרו", "נמי", "יצא"]
def paragraph18 : List String := ["ואי", "אשמעינן", "הך", "משום", "דקא", "פליג", "להו", "אבל", "התם", "דלא", "פליג", "ביה", "אימא", "לא", "צריכא"]
def context102bp10 : List String := ["מתני׳", "האומר", "הרי", "עלי", "במחבת", "והביא", "במרחשת", "במרחשת", "והביא", "במחבת", "מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"]
def context102bp12 : List String := ["האומר", "הרי", "עלי", "שני", "עשרונות", "להביא", "בכלי", "אחד", "והביא", "בשני", "כלים", "בשני", "כלים", "והביא", "בכלי", "אחד", "מה", "שהביא", "הביא", "וידי", "חובתו", "לא", "יצא"]
def context102bp19 : List String := ["תנו", "רבנן", "מה", "שהביא", "הביא", "וידי", "נדרו", "לא", "יצא", "ר'", "שמעון", "אומר", "אף", "ידי", "נדרו", "נמי", "יצא:"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18

def meets (panOK groupingOK : Bool) := panOK && groupingOK

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context102bp19.drop 10).take 7 = ["שמעון", "אומר", "אף", "ידי", "נדרו", "נמי", "יצא:"]) else
  false

theorem samePan (p g : Bool) :
    ((context102bp10.drop 4).take 3 = ["במחבת", "והביא", "במרחשת"] ∧
     (context102bp12.drop 6).take 5 = ["בכלי", "אחד", "והביא", "בשני", "כלים"] ∧
     (words.drop 0).take 3 = ["גמ׳", "וצריכא", "דאי"] ∧
     (words.drop 12).take 5 = ["אבל", "הכא", "דאידי", "ואידי", "במחבת"]) ∧
    (meets p g ≠ p ↔ p = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem sameGrouping (p g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 8 = ["אבל", "התם", "דלא", "פליג", "ביה", "אימא", "לא", "צריכא"]) ∧
    (meets p g ≠ g ↔ p = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.TwoIndependentChangesToAVow
