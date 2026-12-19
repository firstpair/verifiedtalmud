import VerifiedTalmud.Catalog
/-! 2b:1–2, 2b:3–5, 2b:6–7, 2b:8–9, 2b:10–12, 2b:14, 2b:15. The verse from Jeremiah supplies the field purchase parallel. The discussion distinguishes the initial scriptural term from the later rabbinic term. Test two requirements for describing both transitions by the man’s acts. Entry needs her consent, and death can end the bond without an act of transfer by him. They concern different stages. Record feminine three and masculine seven in the order of the examples. Use the discourse topic in each contrast. Torah takes the feminine and warfare the masculine. The mishnah likewise contrasts its subject here with the man undergoing examination. The answer extends the heading from union to money and document because of their relation to it. Rabbi Shimon’s separate explanation appeals to customary pursuit. Eating and drinking in excess exemplify customary causes among the seven checks. The examples do not exhaust the list. Three comparisons align it with trees. The response on the next page relates the one vegetable comparison to growth with all water and determining the tithe year at picking. -/
namespace Talmud.WhyTheMishnahUsesWays
open Catalog

def paragraph1 : List String := ["אי", "נמי", "שדות", "בכסף", "יקנו", "(ירמיה", "לב,מד)", "תני", "האישה", "נקנית"]
def paragraph2 : List String := ["וניתני", "התם", "האיש", "קונה", "מעיקרא", "תני", "לישנא", "דאורייתא", "ולבסוף", "תני", "לישנא", "דרבנן", "ומאי", "לישנא", "דרבנן", "דאסר", "לה", "אכולי", "עלמא", "כהקדש"]
def paragraph3 : List String := ["וניתני", "הכא", "האיש", "קונה", "משום", "דקא", "בעי", "למיתנא", "סיפא", "וקונה", "את", "עצמה", "בדידה", "תנא", "נמי", "רישא", "בדידה"]
def paragraph4 : List String := ["וניתני", "האיש", "קונה", "ומקנה", "משום", "דאיכא", "מיתת", "הבעל", "דלאו", "איהו", "קא", "מקני", "מן", "שמיא", "הוא", "דמקני", "לה"]
def paragraph5 : List String := ["ואי", "בעית", "אימא", "אי", "תנא", "קונה", "ה\"א", "אפילו", "בעל", "כרחה", "תנא", "האשה", "נקנית", "דמדעתה", "אין", "שלא", "מדעתה", "לא"]
def paragraph6 : List String := ["ומאי", "איריא", "דתני", "שלוש", "ליתני", "שלושה", "משום", "דקא", "בעי", "למיתני", "דרך", "ודרך", "לשון", "נקבה", "הוא", "דכתיב", "והדעת", "להם", "את", "הדרך", "ילכו", "בה", "(שמות", "יח,כ)"]
def paragraph7 : List String := ["ואלא", "הא", "דתניא", "בשבעה", "דרכים", "בודקין", "את", "הזב", "ניתני", "שבע", "משום", "דקא", "בעי", "למיתני", "דרך", "ואשכחן", "דרך", "דאיקרי", "לשון", "זכר", "דכתיב", "בדרך", "אחד", "יצאו", "אליך", "ובשבעה", "דרכים", "ינוסו", "לפניך", "(דברים", "כח,ז)", "אי", "הכי", "קשו", "קראי", "אהדדי", "וקשיא", "נמי", "מתני'", "אהדדי"]
def paragraph8 : List String := ["קראי", "אהדדי", "לא", "קשיין", "הכא", "דבתורה", "קאי", "ותורה", "איקרי", "לשון", "נקבה", "דכתיב", "תורת", "ה'", "תמימה", "משיבת", "נפש", "(תהילים", "יט,ח)", "כתב", "לה", "בלשון", "נקבה", "התם", "דבמלחמה", "קאי", "דדרכו", "של", "איש", "לעשות", "מלחמה", "ואין", "דרכה", "של", "אשה", "לעשות", "מלחמה", "כתב", "לה", "בלשון", "זכר"]
def paragraph9 : List String := ["מתני'", "אהדדי", "לא", "קשיין", "הכא", "דלגבי", "אשה", "קאי", "קתני", "לה", "בלשון", "נקבה", "התם", "דלגבי", "איש", "קאי", "דדרכו", "של", "איש", "ליבדק", "ואין", "דרכה", "של", "אשה", "ליבדק", "דהא", "אשה", "נמי", "באונס", "מיטמאה", "תני", "לשון", "זכר"]
def paragraph10 : List String := ["מ\"ט", "תני", "שלוש", "משום", "דרכים", "ניתני", "דברים", "וניתני", "שלושה", "משום", "דקבעי", "למיתני", "ביאה", "וביאה", "איקרי", "דרך", "דכתיב", "ודרך", "גבר", "בעלמה", "כן", "דרך", "אשה", "מנאפת", "(משלי", "ל,", "יט-כ)"]
def paragraph11 : List String := ["הא", "תינח", "ביאה", "כסף", "ושטר", "מאי", "איכא", "למימר", "משום", "ביאה"]
def paragraph12 : List String := ["ותני", "תרתי", "אטו", "חדא", "הנך", "נמי", "צורך", "ביאה", "נינהו"]
def paragraph14 : List String := ["והא", "דתנן", "בז'", "דרכים", "בודקין", "את", "הזב", "ליתני", "דברים", "התם", "הא", "קמ\"ל", "דדרכא", "דמיכלא", "יתירא", "לאותיי", "לידי", "זיבה", "ודרכה", "דמישתיא", "יתירא", "לאתויי", "לידי", "זיבה"]
def paragraph15 : List String := ["והא", "דתנן", "אתרוג", "שווה", "לאילן", "בג'", "דרכים", "ליתני", "דברים", "משום", "דבעינן", "מתני", "סיפא", "ולירק", "בדרך", "אחד", "סיפא", "נמי", "ניתני", "דבר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph14 ++ paragraph15
def context2bp1 : List String := ["אי", "נמי", "שדות", "בכסף", "יקנו", "(ירמיה", "לב,מד)", "תני", "האישה", "נקנית"]
def context2bp13 : List String := ["ואי", "בעית", "אימא", "הא", "מני", "ר'", "שמעון", "היא", "דתניא", "ר\"ש", "אומר", "מפני", "מה", "אמרה", "תורה", "כי", "יקח", "איש", "אישה", "(דברים", "כב,יג)", "ולא", "כתב", "כי", "תלקח", "אשה", "לאיש", "מפני", "שדרכו", "של", "איש", "לחזר", "על", "אשה", "ואין", "דרכה", "של", "אשה", "לחזר", "על", "איש", "משל", "לאדם", "שאבדה", "לו", "אבידה", "מי", "חוזר", "על", "מי", "בעל", "האבידה", "מחזר", "על", "אבידתו"]
def context3ap1 : List String := ["התם", "הא", "קמשמע", "לן", "דדרכיה", "דאתרוג", "כירק", "מה", "ירק", "דרכו", "ליגדל", "על", "כל", "מים", "ובשעת", "לקיטתו", "עישורו", "אף", "אתרוג", "דרכו", "ליגדל", "על", "כל", "מים", "ובשעת", "לקיטתו", "עישורו"]
inductive Term where
  | acquisition | consecration
  deriving DecidableEq
def term (early : Bool) := if early then Term.acquisition else Term.consecration
def fits (consents husbandActs : Bool) := consents && husbandActs
inductive Topic where | teaching | warfare | woman | examinedMan
def feminine : Topic → Bool
  | .teaching | .woman => true
  | _ => false
def forms : List String := ["שלוש","שבעה"]
def methods := ["כסף","שטר","ביאה"]
def atPicking (growsOnAllWater : Bool) := growsOnAllWater
def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((context2bp1.drop 5).take 2 = ["(ירמיה", "לב,מד)"]) else
  if p = «shimon-bar-yochai» then decide ((context2bp13.drop 5).take 3 = ["ר'", "שמעון", "היא"]) else
  false

theorem terms  :
    (inPassage «jeremiah» = true ∧
     (words.drop 2).take 3 = ["שדות", "בכסף", "יקנו"] ∧
     (words.drop 14).take 8 = ["מעיקרא", "תני", "לישנא", "דאורייתא", "ולבסוף", "תני", "לישנא", "דרבנן"]) ∧
    (term true = .acquisition ∧ term false = .consecration) := by
  refine ⟨by decide, ?_⟩
  decide

theorem agency (acts consent : Bool) :
    ((words.drop 39).take 3 = ["וקונה", "את", "עצמה"] ∧
     (words.drop 53).take 6 = ["מיתת", "הבעל", "דלאו", "איהו", "קא", "מקני"] ∧
     (words.drop 77).take 5 = ["דמדעתה", "אין", "שלא", "מדעתה", "לא"]) ∧
    (fits false acts = false ∧ fits consent false = false) := by
  refine ⟨by decide, ?_⟩
  cases acts <;> cases consent <;> decide

theorem numbers  :
    ((words.drop 82).take 4 = ["ומאי", "איריא", "דתני", "שלוש"] ∧
     (words.drop 109).take 5 = ["בשבעה", "דרכים", "בודקין", "את", "הזב"]) ∧
    (forms.head? = some "שלוש" ∧ forms[1]? = some "שבעה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem contexts  :
    ((words.drop 151).take 6 = ["דבתורה", "קאי", "ותורה", "איקרי", "לשון", "נקבה"] ∧
     (words.drop 170).take 2 = ["דבמלחמה", "קאי"] ∧
     (words.drop 192).take 3 = ["דלגבי", "אשה", "קאי"] ∧
     (words.drop 199).take 4 = ["התם", "דלגבי", "איש", "קאי"]) ∧
    ([Topic.teaching,.warfare,.woman,.examinedMan].map feminine = [true,false,true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeWays  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 233).take 3 = ["וביאה", "איקרי", "דרך"] ∧
     (words.drop 250).take 5 = ["כסף", "ושטר", "מאי", "איכא", "למימר"] ∧
     (words.drop 261).take 5 = ["הנך", "נמי", "צורך", "ביאה", "נינהו"]) ∧
    (methods.length = 3 ∧ methods.take 2 = ["כסף","שטר"] ∧ methods.drop 2 = ["ביאה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ordinaryCauses  :
    ((words.drop 278).take 3 = ["דדרכא", "דמיכלא", "יתירא"] ∧
     (words.drop 284).take 3 = ["ודרכה", "דמישתיא", "יתירא"]) ∧
    ((["food","drink"] : List String).length + 5 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem citron  :
    ((words.drop 292).take 5 = ["אתרוג", "שווה", "לאילן", "בג'", "דרכים"] ∧
     (words.drop 303).take 3 = ["ולירק", "בדרך", "אחד"]) ∧
    (((context3ap1.drop 17).take 10 = ["אף", "אתרוג", "דרכו", "ליגדל", "על", "כל", "מים", "ובשעת", "לקיטתו", "עישורו"]) ∧ (3 + 1 = 4 ∧ atPicking true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheMishnahUsesWays
