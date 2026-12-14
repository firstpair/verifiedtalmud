import VerifiedTalmud.Catalog
/-! 39a:12–15. Sow six years and release the seventh; the definition adds the years of sowing and release. The first flag marks immersion in fire and the second in water. Rabbi Abahu says the main immersion is in fire, citing the verse about vessels passed through fire. -/
namespace Talmud.SowSixAndReleaseTheSeventh
open Catalog

def paragraph12 : List String := ["א\"ל", "ההוא", "מינא", "לרבי", "אבהו", "אלהיכם", "גחכן", "הוא", "דקאמר", "ליה", "ליחזקאל", "(יחזקאל", "ד,", "ד)", "שכב", "על", "צדך", "השמאלי", "וכתיב", "(יחזקאל", "ד,", "ו)", "ושכבת", "על", "צדך", "הימני", "אתא", "ההוא", "תלמידא", "א\"ל", "מ\"ט", "דשביעתא", "א\"ל", "השתא", "אמינא", "לכו", "מילתא", "דשויא", "לתרוייהו"]
def paragraph13 : List String := ["אמר", "הקב\"ה", "לישראל", "זרעו", "שש", "והשמיטו", "שבע", "כדי", "שתדעו", "שהארץ", "שלי", "היא", "והן", "לא", "עשו", "כן", "אלא", "חטאו", "וגלו", "מנהגו", "של", "עולם", "מלך", "בשר", "ודם", "שסרחה", "עליו", "מדינה", "אם", "אכזרי", "הוא", "הורג", "את", "כולן", "אם", "רחמן", "הוא", "הורג", "חצים", "אם", "רחמן", "מלא", "רחמים", "הוא", "מייסר", "הגדולים", "שבהן", "ביסורין", "אף", "כך", "הקב\"ה", "מייסר", "את", "יחזקאל", "כדי", "למרק", "עונותיהם", "של", "ישראל"]
def paragraph14 : List String := ["א\"ל", "ההוא", "מינא", "לרבי", "אבהו", "אלהיכם", "כהן", "הוא", "דכתיב", "(שמות", "כה,", "ב)", "ויקחו", "לי", "תרומה", "כי", "קבריה", "למשה", "במאי", "טביל", "וכי", "תימא", "במיא", "והכתיב", "(ישעיהו", "מ,", "יב)", "מי", "מדד", "בשעלו", "מים"]
def paragraph15 : List String := ["א\"ל", "בנורא", "טביל", "דכתיב", "(ישעיהו", "סו,", "טו)", "כי", "הנה", "ה'", "באש", "יבא", "ומי", "סלקא", "טבילותא", "בנורא", "א\"ל", "אדרבה", "עיקר", "טבילותא", "בנורא", "הוא", "דכתיב", "(במדבר", "לא,", "כג)", "וכל", "אשר", "לא", "יבא", "באש", "תעבירו", "במים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev cycle (sow release : Nat) : Nat := sow + release
abbrev purifies (fire water : Bool) := fire || water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["לרבי", "אבהו"]) else
  if p = «ezekiel» then decide ((words.drop 9).take 2 = ["ליה", "ליחזקאל"]) else
  if p = «moses» then decide ((words.drop 114).take 2 = ["קבריה", "למשה"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 42).take 4 = ["זרעו", "שש", "והשמיטו", "שבע"]) ∧
    (cycle 6 1 = 7 ∧ cycle s 1 = s + 1) := by
  refine ⟨by decide, ?_⟩
  unfold cycle
  omega

theorem consequence (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 147).take 3 = ["עיקר", "טבילותא", "בנורא"]) ∧
    (purifies true w = true ∧ purifies false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SowSixAndReleaseTheSeventh
