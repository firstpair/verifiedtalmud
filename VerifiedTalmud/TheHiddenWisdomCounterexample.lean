import VerifiedTalmud.Catalog
/-! 5a:11. Encode the proposed linguistic rule as an implication. Abaye pairs the passages from Job to challenge Rava, taking the second as a denial of antecedent knowledge of the value. In Abaye’s account of Rabbi’s view, general instruction can supply initial knowledge. The case of a child raised without it preserves a way to lack such knowledge. -/
namespace Talmud.TheHiddenWisdomCounterexample
open Catalog

def words : List String := ["ותו", "גבי", "תורה", "דכתיב", "(איוב", "כח,", "כא)", "ונעלמה", "מעיני", "כל", "חי", "ומעוף", "השמים", "נסתרה", "מכלל", "דאיכא", "דהוה", "ידע", "ביה", "והכתיב", "(איוב", "כח,", "יג)", "לא", "ידע", "אנוש", "ערכה"]
def context5ap8 : List String := ["אמר", "מר", "ונעלם", "מכלל", "שידע", "מאי", "משמע", "אמר", "רבא", "מדלא", "כתיב", "והיא", "עלומה", "ממנו"]
def context5ap9 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "גבי", "סוטה", "דכתיב", "(במדבר", "ה,", "יג)", "ונעלם", "מעיני", "אישה", "מכלל", "דהוי", "ידע", "מעיקרא", "אי", "הוה", "ידע", "מי", "בדקו", "לה", "מיא"]
def context5ap12 : List String := ["אלא", "אמר", "אביי", "קסבר", "רבי", "ידיעת", "בית", "רבו", "שמה", "ידיעה"]
def context5ap13 : List String := ["א\"ל", "רב", "פפא", "לאביי", "אלא", "דקתני", "אין", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "מי", "איכא", "דלית", "ליה", "ידיעת", "בית", "רבו", "א\"ל", "אין", "משכחת", "לה", "בתינוק", "שנשבה", "לבין", "הנכרים:"]


def fits (hidden prior : Bool) := !hidden || prior

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 4).take 3 = ["(איוב", "כח,", "כא)"]) else
  if p = «rava» then decide ((context5ap8.drop 7).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((context5ap9.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rabi» then decide ((context5ap12.drop 3).take 2 = ["קסבר", "רבי"]) else
  false

theorem inferenceFromConcealment (hidden knew : Bool) :
    (inPassage «book-of-job» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["ונעלמה", "מעיני", "כל", "חי"] ∧
     (words.drop 23).take 4 = ["לא", "ידע", "אנוש", "ערכה"]) ∧
    (fits hidden knew = false ↔ hidden = true ∧ knew = false) := by
  refine ⟨by decide, ?_⟩
  cases hidden <;> cases knew <;> decide

theorem schoolKnowledge (h remembered taught : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     (context5ap12.drop 5).take 5 = ["ידיעת", "בית", "רבו", "שמה", "ידיעה"] ∧
     (context5ap13.drop 25).take 4 = ["בתינוק", "שנשבה", "לבין", "הנכרים:"] ∧
     (words.drop 14).take 5 = ["מכלל", "דאיכא", "דהוה", "ידע", "ביה"]) ∧
    (fits h (remembered || taught) ≠ fits h remembered ↔ h = true ∧ remembered = false ∧ taught = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases remembered <;> cases taught <;> decide

end Talmud.TheHiddenWisdomCounterexample
