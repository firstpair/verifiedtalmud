import VerifiedTalmud.Catalog
/-! 11a:3–4. The month when the earth brings out grass and the trees are full of fruit is Tishrei. The first flag is trees full of fruit; the second grass sprouting. ר"א is taken to be Rabbi Eliezer ben Hyrcanus, as in this well-known dispute with Rabbi Yehoshua, and as the English reads. The month when the earth is full of grass and the trees are only putting out fruit is Nisan, not Tishrei. -/
namespace Talmud.CreationInTishreiOrNisan
open Catalog

def paragraph3 : List String := ["תניא", "ר\"א", "אומר", "מנין", "שבתשרי", "נברא", "העולם", "שנאמר", "(בראשית", "א,", "יא)", "ויאמר", "אלהים", "תדשא", "הארץ", "דשא", "עשב", "מזריע", "זרע", "עץ", "פרי", "איזהו", "חדש", "שהארץ", "מוציאה", "דשאים", "ואילן", "מלא", "פירות", "הוי", "אומר", "זה", "תשרי", "ואותו", "הפרק", "זמן", "רביעה", "היתה", "וירדו", "גשמים", "וצימחו", "שנא'", "(בראשית", "ב,", "ו)", "ואד", "יעלה", "מן", "הארץ"]
def paragraph4 : List String := ["ר'", "יהושע", "אומר", "מנין", "שבניסן", "נברא", "העולם", "שנא'", "(בראשית", "א,", "יב)", "ותוצא", "הארץ", "דשא", "עשב", "מזריע", "זרע", "ועץ", "עושה", "פרי", "איזהו", "חדש", "שהארץ", "מליאה", "דשאים", "ואילן", "מוציא", "פירות", "הוי", "אומר", "זה", "ניסן", "ואותו", "הפרק", "זמן", "בהמה", "וחיה", "ועוף", "שמזדווגין", "זה", "אצל", "זה", "שנאמר", "(תהלים", "סה,", "יד)", "לבשו", "כרים", "הצאן", "וגו'"]

def words : List String := paragraph3 ++ paragraph4
abbrev isTishrei (treesFullOfFruit grassSprouting : Bool) := treesFullOfFruit && grassSprouting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 49).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 23).take 10 = ["שהארץ", "מוציאה", "דשאים", "ואילן", "מלא", "פירות", "הוי", "אומר", "זה", "תשרי"]) ∧
    (isTishrei t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 71).take 10 = ["שהארץ", "מליאה", "דשאים", "ואילן", "מוציא", "פירות", "הוי", "אומר", "זה", "ניסן"]) ∧
    (isTishrei false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CreationInTishreiOrNisan
