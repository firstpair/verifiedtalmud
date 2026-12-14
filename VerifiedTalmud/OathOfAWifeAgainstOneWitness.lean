import VerifiedTalmud.Catalog
/-! 87b:12–14. The flags record that she swears in order to collect and that the claim concerns liened land. Torah oaths are taken to be exempt from paying, and no oath is taken on a denial of liened land. A rabbinic oath, to set the husband’s mind at rest, since neither condition for a Torah oath is met. Rami bar Ḥama had assumed a Torah oath. -/
namespace Talmud.OathOfAWifeAgainstOneWitness
open Catalog

def paragraph12 : List String := ["עד", "אחד", "מעידה", "שהיא", "פרועה:", "סבר", "רמי", "בר", "חמא", "למימר", "שבועה", "דאורייתא", "דכתיב", "(דברים", "יט,", "טו)", "לא", "יקום", "עד", "אחד", "באיש", "לכל", "עון", "ולכל", "חטאת", "לכל", "עון", "ולכל", "חטאת", "הוא", "דאינו", "קם", "אבל", "קם", "הוא", "לשבועה", "ואמר", "מר", "כל", "מקום", "שהשנים", "מחייבין", "אותו", "ממון", "אחד", "מחייבו", "שבועה"]
def paragraph13 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דכל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "והיא", "נשבעת", "ונוטלת", "ועוד", "אין", "נשבעין", "על", "כפירת", "שיעבוד", "קרקעות"]
def paragraph14 : List String := ["אלא", "אמר", "רבא", "מדרבנן", "כדי", "להפיס", "דעתו", "של", "בעל"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev torahOathPossible (swearsToTake aboutLand : Bool) := !swearsToTake && !aboutLand

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 5).take 5 = ["סבר", "רמי", "בר", "חמא", "למימר"]) else
  if p = «rava» then decide ((words.drop 47).take 3 = ["אמר", "רבא", "שתי"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 3 = ["שתי", "תשובות", "בדבר"]) ∧
    (torahOathPossible true l = false ∧ torahOathPossible s true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 69).take 9 = ["אלא", "אמר", "רבא", "מדרבנן", "כדי", "להפיס", "דעתו", "של", "בעל"]) ∧
    (torahOathPossible false false = true ∧ torahOathPossible true x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OathOfAWifeAgainstOneWitness
