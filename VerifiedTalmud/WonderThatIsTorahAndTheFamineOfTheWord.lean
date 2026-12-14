import VerifiedTalmud.Catalog
/-! 138b:9–10. The first flag marks reading the verse of the curses alone, the second the parallel in Isaiah, “a wonder and a marvel”, said of wisdom. From the curse alone the wonder is unknown; the parallel identifies it as Torah. The flags mark a famine of bread, a thirst for water, and a hunger to hear the word of God. The verse denies the first two and asserts the third. -/
namespace Talmud.WonderThatIsTorahAndTheFamineOfTheWord
open Catalog

def paragraph9 : List String := ["תורה", "דאמר", "רב", "עתידה", "תורה", "שתשתכח", "מישראל", "שנאמר", "(דברים", "כח,", "נט)", "והפלא", "ה'", "את", "מכותך", "הפלאה", "זו", "איני", "יודע", "מהו", "כשהוא", "אומר", "(ישעיהו", "כט,", "יד)", "לכן", "הנני", "יוסיף", "להפליא", "את", "העם", "הזה", "הפלא", "ופלא", "הוי", "אומר", "הפלאה", "זו", "תורה"]
def paragraph10 : List String := ["ת\"ר", "כשנכנסו", "רבותינו", "לכרם", "ביבנה", "אמרו", "עתידה", "תורה", "שתשתכח", "מישראל", "שנאמר", "(עמוס", "ח,", "יא)", "הנה", "ימים", "באים", "נאם", "ה'", "אלהים", "והשלחתי", "רעב", "בארץ", "לא", "רעב", "ללחם", "ולא", "צמא", "למים", "כי", "אם", "לשמוע", "את", "דברי", "ה'", "וכתיב", "(עמוס", "ח,", "יב)", "ונעו", "מים", "עד", "ים", "ומצפון", "ועד", "מזרח", "ישוטטו", "לבקש", "את", "דבר", "ה'", "ולא", "ימצאו"]

def words : List String := paragraph9 ++ paragraph10
abbrev wonderIdentified (_deuteronomyAlone isaiahParallel : Bool) := isaiahParallel
abbrev famineOf (bread water word : Bool) := !bread && !water && word

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 32).take 7 = ["הפלא", "ופלא", "הוי", "אומר", "הפלאה", "זו", "תורה"]) ∧
    (wonderIdentified d false = false ∧ wonderIdentified d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 62).take 11 = ["לא", "רעב", "ללחם", "ולא", "צמא", "למים", "כי", "אם", "לשמוע", "את", "דברי"]) ∧
    (famineOf false false true = true ∧ famineOf true w d = false ∧ famineOf b true d = false ∧ famineOf false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> cases b <;> decide

end Talmud.WonderThatIsTorahAndTheFamineOfTheWord
