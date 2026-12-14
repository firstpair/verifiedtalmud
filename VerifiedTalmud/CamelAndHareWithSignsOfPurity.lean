import VerifiedTalmud.Catalog
/-! 10a:10–11. The flags mark a kosher species and Rabbi Shimon’s ruling for animals with a sign of purity. A kosher carcass needs no intention; a non-kosher one does. The same flags. On his view the camel, hare, hyrax and pig, which have a sign of purity, also need no intention. -/
namespace Talmud.CamelAndHareWithSignsOfPurity
open Catalog

def paragraph10 : List String := ["תא", "שמע", "נבלת", "בהמה", "טהורה", "בכל", "מקום", "ונבלת", "עוף", "הטהור", "והחלב", "בשווקים", "אינן", "צריכין", "מחשבה", "ולא", "הכשר", "הא", "טמאה", "בעיא", "מחשבה"]
def paragraph11 : List String := ["וכי", "תימא", "הא", "מני", "רבי", "שמעון", "היא", "הא", "מדסיפא", "רבי", "שמעון", "הוי", "רישא", "לאו", "רבי", "שמעון", "דקתני", "סיפא", "רבי", "שמעון", "אומר", "אף", "הגמל", "והארנבת", "והשפן", "והחזיר", "אינן", "צריכין", "לא", "מחשבה", "ולא", "הכשר", "ואמר", "רבי", "שמעון", "מה", "טעם", "הואיל", "ויש", "בהן", "סימני", "טהרה"]

def words : List String := paragraph10 ++ paragraph11
abbrev needsIntention (kosher shimonSigns : Bool) : Bool := !kosher && !shimonSigns

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 5 = ["רבי", "שמעון", "אומר", "אף", "הגמל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 9 = ["אינן", "צריכין", "מחשבה", "ולא", "הכשר", "הא", "טמאה", "בעיא", "מחשבה"]) ∧
    (needsIntention true s = false ∧ needsIntention false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 5 = ["הואיל", "ויש", "בהן", "סימני", "טהרה"]) ∧
    (needsIntention false true = false ∧ (needsIntention k s = true → s = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.CamelAndHareWithSignsOfPurity
