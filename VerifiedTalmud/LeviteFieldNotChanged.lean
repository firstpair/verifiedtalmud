import VerifiedTalmud.Catalog
/-! 33b:14–15. A true flag marks the cities of the Levites. Rabbi Elazar reads the verse as forbidding change, since sale itself is implied elsewhere. -/
namespace Talmud.LeviteFieldNotChanged
open Catalog

def paragraph14 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "במה", "דברים", "אמורים", "בערי", "הלוים", "אבל", "בערי", "ישראל", "עושין", "וכו'", "דכולי", "עלמא", "מיהא", "בדלוים", "לא", "משנינן", "מנא", "הני", "מילי"]
def paragraph15 : List String := ["אמר", "רבי", "אלעזר", "דאמר", "קרא", "(ויקרא", "כה,", "לד)", "ושדה", "מגרש", "עריהם", "לא", "ימכר", "מאי", "לא", "ימכר", "אילימא", "לא", "ימכר", "כלל", "והא", "מדכתיב", "גאולת", "עולם", "תהיה", "ללוים", "מכלל", "דמזבני", "אלא", "מאי", "לא", "ימכר", "לא", "ישנה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayConvert (levite : Bool) := !levite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 4 = ["אבל", "בערי", "ישראל", "עושין"]) ∧
    (mayConvert l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 36).take 3 = ["מאי", "לא", "ימכר"] ∧
     (words.drop 55).take 2 = ["לא", "ישנה:"]) ∧
    (mayConvert a = mayConvert b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LeviteFieldNotChanged
