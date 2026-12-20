import VerifiedTalmud.Catalog
/-! 110b:7–8, 110b:10–11, 110b:12. In the alternative to Ravina’s derivation, distinguish the inheritance preference from the promise of long days. The difference in scope affects daughters. Paternal family supplies the inheritance rule directly. Rabba’s analogy to Jacob’s sons is reassigned to levirate marriage. Compare just the common-parent criterion. The daughter inheriting two tribal portions supplies direct evidence of maternal inheritance. The following argument extends eligibility to a son by an a fortiori step. Keep eligibility separate from priority. -/
namespace Talmud.WhenChildrenMeansSons
open Catalog

def paragraph7 : List String := ["ואי", "בעית", "אימא", "מהכא", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "בניכם", "ולא", "בנותיכם", "אלא", "מעתה", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "ה\"נ", "בניכם", "ולא", "בנותיכם"]
def paragraph8 : List String := ["ברכה", "שאני:"]
def paragraph10 : List String := ["ולמה", "לי", "(במדבר", "כז,", "יא)", "ממשפחתו", "וירש", "אותה", "כתיב", "משפחת", "אב", "קרויה", "משפחה", "משפחת", "אם", "אינה", "קרויה", "משפחה"]
def paragraph11 : List String := ["אין", "הכי", "נמי", "וכי", "איתמר", "דרבה", "לענין", "יבום", "איתמר:"]
def paragraph12 : List String := ["והאיש", "את", "אמו", "וכו':", "מנא", "הני", "מילי", "דתנו", "רבנן"]
def context110bp9 : List String := ["והאחין", "מן", "האב", "נוחלין", "ומנחילין", "וכו':", "מנלן", "אמר", "רבה", "אתיא", "אחוה", "אחוה", "מבני", "יעקב", "מה", "להלן", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]
def context110bp5 : List String := ["רבינא", "אמר", "מהכא", "(במדבר", "כז,", "יא)", "הקרוב", "אליו", "הקרוב", "קרוב", "קודם"]
def context111ap1 : List String := ["(במדבר", "לו,", "ח)", "וכל", "בת", "יורשת", "נחלה", "ממטות", "בני", "ישראל", "היאך", "בת", "יורשת", "שני", "מטות", "אלא", "זו", "שאביה", "משבט", "אחד", "ואמה", "משבט", "אחר", "ומתו", "וירשתן"]
def context111ap2 : List String := ["ואין", "לי", "אלא", "בת", "בן", "מנין", "אמרת", "קל", "וחומר", "ומה", "בת", "שהורע", "כחה", "בנכסי", "האב", "יפה", "כחה", "בנכסי", "האם", "בן", "שיפה", "כחו", "בנכסי", "האב", "אינו", "דין", "שיפה", "כחו", "בנכסי", "האם", "וממקום", "שבאת", "מה", "להלן", "בן", "קודם", "לבת", "אף", "כאן", "בן", "קודם", "לבת"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph10 ++ paragraph11 ++ paragraph12

def termApplies (blessing son : Bool) := blessing || son
def brother (sameFather _sameMother : Bool) := sameFather
def canInherit (direct analogy : Bool) := direct || analogy

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context110bp9.drop 7).take 2 = ["אמר", "רבה"]) else
  if p = «jacob» then decide ((context110bp9.drop 12).take 2 = ["מבני", "יעקב"]) else
  if p = «ravina-(i)» then decide ((context110bp5.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem twoContexts (son : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 7).take 4 = ["והתנחלתם", "אותם", "לבניכם", "אחריכם"] ∧
     (words.drop 28).take 2 = ["ברכה", "שאני:"]) ∧
    ((termApplies true son ≠ termApplies false son ↔ son = false)) := by
  refine ⟨by decide, ?_⟩
  cases son <;> decide

theorem whichArgument (father mother : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 39).take 9 = ["משפחת", "אב", "קרויה", "משפחה", "משפחת", "אם", "אינה", "קרויה", "משפחה"] ∧
     (words.drop 51).take 6 = ["וכי", "איתמר", "דרבה", "לענין", "יבום", "איתמר:"]) ∧
    (brother father mother = brother father (!mother) ∧ brother false true = false) := by
  refine ⟨by decide, ?_⟩
  cases father <;> cases mother <;> decide

theorem mother (step : Bool) :
    ((context111ap1.drop 17).take 8 = ["שאביה", "משבט", "אחד", "ואמה", "משבט", "אחר", "ומתו", "וירשתן"] ∧
     (context111ap2.drop 4).take 5 = ["בן", "מנין", "אמרת", "קל", "וחומר"] ∧
     (words.drop 57).take 9 = ["והאיש", "את", "אמו", "וכו':", "מנא", "הני", "מילי", "דתנו", "רבנן"]) ∧
    (canInherit true step = true ∧ canInherit false step = step) := by
  refine ⟨by decide, ?_⟩
  cases step <;> decide

end Talmud.WhenChildrenMeansSons
