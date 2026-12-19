import VerifiedTalmud.Catalog
/-! 89b:11, 89b:19. Count tenths of an ephah for the flour alone. Compare the two tenths stated here with the standard one for a lamb, without extending the multiplier to liquids. Rabbi Abba points to a voluntary route when the obligatory designation fails. In the cases under comparison burnt offerings have that route, while a voluntary guilt offering is unavailable. -/
namespace Talmud.DoubleFlourAndVoluntaryOfferings
open Catalog

def paragraph11 : List String := ["כבש", "הבא", "עם", "העומר:", "תנו", "רבנן", "(ויקרא", "כג,", "יג)", "ומנחתו", "שני", "עשרונים", "לימד", "על", "כבש", "הבא", "עם", "העומר", "שמנחתו", "כפולה"]
def paragraph19 : List String := ["ר'", "אבא", "אמר", "בשלמא", "הנך", "עולות", "נינהו"]

def words : List String := paragraph11 ++ paragraph19
def context89bp19 : List String := ["ר'", "אבא", "אמר", "בשלמא", "הנך", "עולות", "נינהו"]
def context90ap1 : List String := ["אי", "לא", "חזו", "לעולת", "חובה", "קרבי", "לעולת", "נדבה", "אלא", "הכא", "אי", "לא", "מוקמית", "ליה", "במילתיה", "אשם", "נדבה", "מי", "איכא"]
def tenths (omer : Bool) := if omer then 2 else 1
def otherRoute (burnt stillDue : Bool) := burnt && !stillDue
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context89bp19.drop 0).take 3 = ["ר'", "אבא", "אמר"]) else
  false

theorem doubleAmount  :
    ((words.drop 12).take 8 = ["לימד", "על", "כבש", "הבא", "עם", "העומר", "שמנחתו", "כפולה"]) ∧
    (tenths true = 2 * tenths false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem anotherCategory (burnt : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 23).take 4 = ["בשלמא", "הנך", "עולות", "נינהו"]) ∧
    (((context90ap1.drop 15).take 4 = ["אשם", "נדבה", "מי", "איכא"]) ∧ (otherRoute burnt false = burnt ∧ otherRoute burnt true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases burnt <;> decide

end Talmud.DoubleFlourAndVoluntaryOfferings
