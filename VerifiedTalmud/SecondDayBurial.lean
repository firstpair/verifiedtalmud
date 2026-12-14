import VerifiedTalmud.Catalog
/-! 22a:17. The second flag marks the second festival day. The first flag marks Rosh Hashanah. The statement cited by Rav Ashi extends the rule to it. -/
namespace Talmud.SecondDayBurial
open Catalog

def words : List String := ["אמימר", "שרא", "למכחל", "עינא", "ביו\"ט", "שני", "של", "ראש", "השנה", "אמר", "ליה", "רב", "אשי", "לאמימר", "והאמר", "רבא", "מת", "ביום", "טוב", "ראשון", "יתעסקו", "בו", "עממין", "ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל", "ואפילו", "בשני", "ימים", "טובים", "של", "ראש", "השנה"]

abbrev byIsrael (_roshHashanah second : Bool) := second

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 1 = ["אשי"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 12 = ["ביום", "טוב", "ראשון", "יתעסקו", "בו", "עממין", "ביום", "טוב", "שני", "יתעסקו", "בו", "ישראל"]) ∧
    (byIsrael r s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 7 = ["ואפילו", "בשני", "ימים", "טובים", "של", "ראש", "השנה"]) ∧
    (byIsrael true s = byIsrael false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondDayBurial
