import VerifiedTalmud.Catalog
/-! 9b:7–8. The flags mark idolatry, forbidden relations and bloodshed; the verse about Manasseh’s innocent blood shows the third, and any one of them is counted. The Second Temple fell for causeless hatred alone, which teaches that it weighs as much as idolatry, forbidden relations and bloodshed together. -/
namespace Talmud.CauselessHatredWeighsAsThreeSins
open Catalog

def paragraph7 : List String := ["שפיכות", "דמים", "דכתיב", "(מלכים", "ב", "כא,", "טז)", "וגם", "דם", "נקי", "שפך", "מנשה", "[הרבה", "מאד]", "עד", "אשר", "מלא", "את", "ירושלם", "פה", "לפה"]
def paragraph8 : List String := ["אבל", "מקדש", "שני", "שהיו", "עוסקין", "בתורה", "ובמצות", "וגמילות", "חסדים", "מפני", "מה", "חרב", "מפני", "שהיתה", "בו", "שנאת", "חנם", "ללמדך", "ששקולה", "שנאת", "חנם", "כנגד", "שלש", "עבירות", "ע\"ז", "גלוי", "עריות", "ושפיכות", "דמים"]

def words : List String := paragraph7 ++ paragraph8
abbrev firstTempleFalls (idolatry incest bloodshed : Bool) := idolatry || incest || bloodshed
abbrev sinWeight (hatred idolatry incest bloodshed : Bool) : Nat := (if hatred then 3 else 0) + (if idolatry then 1 else 0) + (if incest then 1 else 0) + (if bloodshed then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 11).take 1 = ["מנשה"]) else
  false

theorem textualCase (i n : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 7).take 5 = ["וגם", "דם", "נקי", "שפך", "מנשה"]) ∧
    (firstTempleFalls i n true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (i n b : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 39).take 6 = ["ששקולה", "שנאת", "חנם", "כנגד", "שלש", "עבירות"]) ∧
    (sinWeight true false false false = sinWeight false true true true ∧ sinWeight false i n b ≤ 3) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> cases b <;> decide

end Talmud.CauselessHatredWeighsAsThreeSins
