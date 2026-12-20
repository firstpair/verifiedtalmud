import VerifiedTalmud.Catalog
/-! 2a:4–5, 2a:6, 2a:8–10, 2a:11–12, 2a:13–14. Treat the association of wine with wrongdoing and the suggested response of abstinence as consecutive links in the explanation of placement. No universal causal claim about wine is taken as a premise. Use true for substitute names and false for incomplete declarations. In the report attributed to Rava or stated anonymously, adding the latter heading places it first under reversed explanation. Code each permitted heading as true and each prohibition as false. The three paired headings are alike in explaining their last, prohibitive heading first. Use true for the observed first explanation. In the animal list it is the camel. In the four inheritance classes it is the reciprocal case, described as fundamental in the continuation. Reversal misses both. For paired headings with permission first, compare a direct restriction on oneself with a restriction arising through an animal. This local explanation leaves the order for inheritance and vows open. -/
namespace Talmud.OrderOfExamplesInNazir
open Catalog

def paragraph4 : List String := ["גמ׳", "מכדי", "תנא", "בסדר", "נשים", "קאי", "מאי", "טעמא", "תני", "נזיר"]
def paragraph5 : List String := ["תנא", "אקרא", "קאי", "(דברים", "כד,", "א)", "והיה", "אם", "לא", "תמצא", "חן", "בעיניו", "כי", "מצא", "בה", "ערות", "דבר", "וה\"ק", "מי", "גרם", "לה", "לעבירה", "יין", "וקאמר", "כל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]
def paragraph6 : List String := ["פתח", "בכינויין", "ומפרש", "ידות"]
def paragraph8 : List String := ["ולפרוש", "כינויי", "ברישא", "תנא", "מההוא", "דסליק", "ההוא", "מפרש", "ברישא", "כדתנן", "במה", "מדליקין", "ובמה", "אין", "מדליקין", "ומפרש", "אין", "מדליקין", "ברישא"]
def paragraph9 : List String := ["במה", "טומנין", "ובמה", "אין", "טומנין", "ומפרש", "אין", "טומנין", "ברישא"]
def paragraph10 : List String := ["במה", "אשה", "יוצאה", "ובמה", "אינה", "יוצאה", "ומפרש", "לא", "תצא", "אשה", "ברישא"]
def paragraph11 : List String := ["והתנן", "במה", "בהמה", "יוצאה", "ובמה", "אינה", "יוצאה", "ומפרש", "יוצא", "גמל", "ברישא"]
def paragraph12 : List String := ["יש", "נוחלין", "ומנחילין", "נוחלין", "ולא", "מנחילין", "מנחילין", "ולא", "נוחלין", "לא", "נוחלין", "ולא", "מנחילין", "ומפרש", "אלו", "נוחלין", "ומנחילין", "ברישא"]
def paragraph13 : List String := ["אלא", "לעולם", "תני", "הכי", "ותני", "הכי"]
def paragraph14 : List String := ["אלא", "התם", "דאיסורא", "דנפשיה", "הוא", "מפרש", "איסורא", "דנפשיה", "ברישא", "גבי", "בהמה", "דאיסורא", "איידי", "בהמה", "הוא", "דאתי", "מפרש", "היתירא", "ברישא"]
def context2ap7 : List String := ["אמר", "רבא", "ואיתימא", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "כל", "כינויי", "נזירות", "כנזירות", "וידות", "נזירות", "כנזירות", "ואלו", "הן", "ידות", "האומר", "אהא", "הרי", "זה", "נזיר"]
def context2ap1 : List String := ["מתני׳", "כל", "כינויי", "נזירות", "כנזירות"]
def context2ap2 : List String := ["האומר", "אהא", "הרי", "זה", "נזיר", "או", "אהא", "נאה", "נזיר", "נזיק", "נזיח", "פזיח", "הרי", "זה", "נזיר", "הריני", "כזה", "הריני", "מסלסל", "הריני", "מכלכל", "הרי", "עלי", "לשלח", "פרע", "הרי", "זה", "נזיר"]
def context2bp1 : List String := ["גבי", "יש", "נוחלין", "נמי", "מפרש", "עיקר", "נחלה", "ברישא"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def lastFirst (order : List Bool) := order.reverse
def contrast (firstIsPermit direct : Bool) :=
  if direct then !firstIsPermit else firstIsPermit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context2ap7.drop 0).take 4 = ["אמר", "רבא", "ואיתימא", "כדי"]) else
  false

theorem placement (association response : Bool) :
    ((words.drop 3).take 7 = ["בסדר", "נשים", "קאי", "מאי", "טעמא", "תני", "נזיר"] ∧
     (words.drop 34).take 8 = ["כל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]) ∧
    ((association && response) = false ↔ association = false ∨ response = false) := by
  refine ⟨by decide, ?_⟩
  cases association <;> cases response <;> decide

theorem elliptical :
    (inPassage «rava» = true ∧
     (context2ap1.drop 1).take 4 = ["כל", "כינויי", "נזירות", "כנזירות"] ∧
     (context2ap2.drop 0).take 5 = ["האומר", "אהא", "הרי", "זה", "נזיר"] ∧
     (words.drop 42).take 4 = ["פתח", "בכינויין", "ומפרש", "ידות"]) ∧
    ((lastFirst [true]).head? = some true ∧ (lastFirst [true,false]).head? = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeParallels :
    ((words.drop 56).take 5 = ["במה", "מדליקין", "ובמה", "אין", "מדליקין"] ∧
     (words.drop 70).take 4 = ["ומפרש", "אין", "טומנין", "ברישא"] ∧
     (words.drop 80).take 5 = ["ומפרש", "לא", "תצא", "אשה", "ברישא"]) ∧
    (([true,false] :: [[true,false],[true,false]]).map (fun xs => (lastFirst xs).head?) = [some false,some false,some false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem counterexamples :
    ((context2bp1.drop 4).take 4 = ["מפרש", "עיקר", "נחלה", "ברישא"] ∧
     (words.drop 92).take 4 = ["ומפרש", "יוצא", "גמל", "ברישא"] ∧
     (words.drop 109).take 5 = ["ומפרש", "אלו", "נוחלין", "ומנחילין", "ברישא"]) ∧
    ((lastFirst [true,false]).head? ≠ some true ∧ (lastFirst [true,false,false,false]).head? ≠ some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem agency (d : Bool) :
    ((words.drop 114).take 6 = ["אלא", "לעולם", "תני", "הכי", "ותני", "הכי"] ∧
     (words.drop 132).take 7 = ["איידי", "בהמה", "הוא", "דאתי", "מפרש", "היתירא", "ברישא"]) ∧
    (contrast true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OrderOfExamplesInNazir
