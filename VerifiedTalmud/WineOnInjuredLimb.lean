import VerifiedTalmud.Catalog
/-! 109a:4–6. The first flag marks vinegar in place of wine. The second marks the delicate people of Meḥoza, for whom Rava says even wine heals. The added flag marks a wound on the back of the hand or foot, which Rav treats as an internal wound. Other wounds follow the first test. -/
namespace Talmud.WineOnInjuredLimb
open Catalog

def paragraph4 : List String := ["ואמר", "מר", "עוקבא", "מי", "שנגפה", "ידו", "או", "רגלו", "צומתה", "ביין", "ואינו", "חושש", "איבעיא", "להו", "חלא", "מאי", "אמר", "רב", "הלל", "לרב", "אשי", "כי", "הוינא", "בי", "רב", "כהנא", "אמרי", "חלא", "לא", "אמר", "רבא", "והני", "בני", "מחוזא", "כיון", "דמפנקי", "אפילו", "חמרא", "נמי", "מסי", "להו"]
def paragraph5 : List String := ["רבינא", "איקלע", "לבי", "רב", "אשי", "חזייה", "דדריכא", "ליה", "חמרא", "אגבא", "דכרעיה", "ויתיב", "קא", "צמית", "ליה", "בחלא", "אמר", "ליה", "לא", "סבר", "לה", "מר", "להא", "דאמר", "רב", "הילל", "חלא", "לא", "א\"ל", "גב", "היד", "וגב", "הרגל", "שאני"]
def paragraph6 : List String := ["איכא", "דאמרי", "חזייה", "דקא", "צמית", "ליה", "בחמרא", "אמר", "ליה", "לא", "סבר", "לה", "מר", "להא", "דאמר", "רבא", "הני", "בני", "מחוזא", "כיון", "דמפנקי", "אפי'", "חמרא", "נמי", "מסי", "להו", "ומר", "נמי", "הא", "מפנק", "אמר", "ליה", "גב", "היד", "וגב", "הרגל", "שאני", "דאמר", "רב", "אדא", "בר", "מתנה", "אמר", "רב", "גב", "היד", "וגב", "הרגל", "הרי", "הן", "כמכה", "של", "חלל", "ומחללין", "עליהן", "את", "השבת"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permitted (vinegar pampered : Bool) := !vinegar && !pampered
abbrev allowed (vinegar pampered back : Bool) := back || permitted vinegar pampered

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 2).take 1 = ["עוקבא"]) else
  if p = «rav-hillel» then decide ((words.drop 18).take 1 = ["הלל"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 1 = ["אשי"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["אמר", "רבא"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 114).take 3 = ["אדא", "בר", "מתנה"]) else
  if p = «rav» then decide ((words.drop 117).take 3 = ["אמר", "רב", "גב"]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-hillel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["צומתה", "ביין", "ואינו", "חושש"] ∧
     (words.drop 27).take 2 = ["חלא", "לא"]) ∧
    (permitted v p = true ↔ v = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence (v p : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-hillel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 119).take 13 = ["גב", "היד", "וגב", "הרגל", "הרי", "הן", "כמכה", "של", "חלל", "ומחללין", "עליהן", "את", "השבת"]) ∧
    (allowed v p true = true ∧ (allowed v p false = true ↔ v = false ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.WineOnInjuredLimb
