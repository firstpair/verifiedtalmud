import VerifiedTalmud.Catalog
/-! 96a:5–6. One in Bethel and one in Dan. Count each warning once. The sender’s name is bracketed in this text and is not modeled. -/
namespace Talmud.DanCalvesAndThreeWarnings
open Catalog

def paragraph5 : List String := ["וירדף", "עד", "דן", "אמר", "רבי", "יוחנן", "כיון", "שבא", "אותו", "צדיק", "עד", "דן", "תשש", "כחו", "ראה", "בני", "בניו", "שעתידין", "לעבוד", "ע\"ז", "בדן", "שנאמר", "(מלכים", "א", "יב,", "כט)", "וישם", "את", "האחד", "בבית", "אל", "ואת", "האחד", "נתן", "בדן", "ואף", "אותו", "רשע", "לא", "נתגבר", "עד", "שהגיע", "לדן", "שנאמר", "(ירמיהו", "ח,", "טז)", "מדן", "נשמע", "נחרת", "סוסיו"]
def paragraph6 : List String := ["אמר", "רבי", "זירא", "אע\"ג", "דשלח", "ר'", "(יהודה", "בן", "בתירא", "מנציבין)", "הזהרו", "בזקן", "ששכח", "תלמודו", "מחמת", "אונסו", "והזהרו", "בוורידין", "כר'", "יהודה", "והזהרו", "בבני", "עמי", "הארץ", "שמהן", "תצא", "תורה", "כי", "הא", "מילתא", "מודעינן", "להו"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 53).take 1 = ["זירא"]) else
  false

theorem textualCase (b d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 9 = ["וישם", "את", "האחד", "בבית", "אל", "ואת", "האחד", "נתן", "בדן"]) ∧
    (b = 1 → d = 1 → b + d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 61).take 6 = ["הזהרו", "בזקן", "ששכח", "תלמודו", "מחמת", "אונסו"] ∧
     (words.drop 67).take 2 = ["והזהרו", "בוורידין"] ∧
     (words.drop 71).take 4 = ["והזהרו", "בבני", "עמי", "הארץ"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DanCalvesAndThreeWarnings
