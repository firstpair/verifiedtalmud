import VerifiedTalmud.Catalog
/-! 55a:1, 55a:4, 55a:19, 55a:25–26. With the wife living, use shared father or shared mother as a sufficient link. Interchanging the shared parent preserves the result. Model the general prohibition before considering the distinct scope of the levirate exception. Either sibling link is enough. As in the parallel reading in Makkot, distinguish his source from Rabbi Yoḥanan’s. For distinct prohibited women count one liability per woman even during one lapse. The priestly prohibition is linked by taking. The next answer links the positive-commandment cases by coming. Each accepted comparison extends the rule, with distinct wording. -/
namespace Talmud.BothLinesAndSeparateCounts
open Catalog

def paragraph1 : List String := ["אלמא", "אחות", "אשתו", "בין", "מן", "האב", "בין", "מן", "האם", "אסורות", "מנלן", "יליף", "מאחותו", "מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם", "אף", "כאן", "בין", "מן", "האב", "בין", "מן", "האם"]
def paragraph4 : List String := ["ואשת", "אח", "גופה", "מנ\"ל", "דתניא", "(ויקרא", "יח,", "טז)", "ערות", "אשת", "אחיך", "לא", "תגלה", "בין", "מן", "האב", "בין", "מן", "האם"]
def paragraph19 : List String := ["נפקא", "ליה", "(ויקרא", "יח,", "יט)", "מואל", "אשה", "בנדת", "טומאתה", "לחייב", "על", "כל", "אשה", "ואשה"]
def paragraph25 : List String := ["העראה", "דחייבי", "לאוין", "דכהונה", "מנלן", "אתיא", "(ויקרא", "כ,", "יד)", "קיחה", "(ויקרא", "כא,", "ז)", "קיחה"]
def paragraph26 : List String := ["דחייבי", "עשה", "מנא", "לן"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph19 ++ paragraph25 ++ paragraph26
def context54bp26 : List String := ["ואם", "בא", "על", "השניה", "לאחר", "מיתת", "הראשונה", "מותר", "בשניה", "וברביעית", "ופוטרות", "צרותיהן", "ואסור", "בשלישית", "ובחמישית"]
def context55ap18 : List String := ["ולרבי", "יצחק", "דאמר", "כל", "חייבי", "כריתות", "בכלל", "היו", "ולמה", "יצתה", "כרת", "באחותו", "לדונו", "בכרת", "ולא", "במלקות", "לחלק", "מנלן"]
def context55ap17 : List String := ["לכדרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "שאם", "עשאן", "כולם", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת"]
def context55bp1 : List String := ["אתיא", "ביאה", "ביאה"]
def sibling (father mother : Bool) := father || mother
def charges (persons : Nat) (_singleLapse : Bool) := persons
def extend (commonWord sameMeaning : Bool) := commonWord && sameMeaning
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context55ap18.drop 0).take 3 = ["ולרבי", "יצחק", "דאמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context55ap17.drop 0).take 2 = ["לכדרבי", "יוחנן"]) else
  false

theorem wifeSister (f m : Bool) :
    ((words.drop 13).take 8 = ["מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם"]) ∧
    (((context54bp26.drop 12).take 3 = ["ואסור", "בשלישית", "ובחמישית"]) ∧ (sibling f m = sibling m f ∧ sibling f true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem brotherWife  :
    ((words.drop 37).take 5 = ["ערות", "אשת", "אחיך", "לא", "תגלה"]) ∧
    (sibling false true = sibling true false ∧ sibling true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem count (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 5 = ["לחייב", "על", "כל", "אשה", "ואשה"]) ∧
    (charges (n+1) true = charges n true + 1) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem twoAnalogies  :
    ((words.drop 71).take 5 = ["קיחה", "(ויקרא", "כא,", "ז)", "קיחה"] ∧
     (words.drop 76).take 4 = ["דחייבי", "עשה", "מנא", "לן"]) ∧
    (((context55bp1.drop 0).take 3 = ["אתיא", "ביאה", "ביאה"]) ∧ (extend true true = true ∧ ("קיחה" : String) ≠ "ביאה")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothLinesAndSeparateCounts
