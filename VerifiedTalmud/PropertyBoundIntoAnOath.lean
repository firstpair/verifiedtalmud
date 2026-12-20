import VerifiedTalmud.Catalog
/-! 100b:10, 100b:19. Rav Sheshet’s proposal is tested against both readings for land. Holding the slave case fixed allows either value for land. Rabbi Yosei bar Ḥanina later limits the grape analogy to produce ready to harvest. Rav Sheshet had asked what the familiar extension of an oath teaches here. A separate movable claim with a qualifying partial admission can bind the rest. Absorbing the goods into the underlying property would prevent that route. -/
namespace Talmud.PropertyBoundIntoAnOath
open Catalog

def paragraph10 : List String := ["אלא", "ממאי", "דסבר", "ר\"מ", "מקשינן", "קרקע", "לעבד", "מה", "עבד", "נשבעין", "אף", "קרקע", "נשבעין", "דלמא", "אעבד", "הוא", "דנשבעין", "אבל", "אקרקע", "לא"]
def paragraph19 : List String := ["אלא", "לעולם", "כדרבי", "הושעיא", "ודקשיא", "לך", "זוקקין", "איצטריך", "סד\"א", "כסות", "עבד", "כעבד", "דמי", "עומרי", "שדה", "כשדה", "דמי", "קמ\"ל:"]
def context100bp5 : List String := ["אלא", "אמר", "רב", "ששת", "הא", "מני", "ר\"מ", "היא", "דאמר", "עבדא", "כמטלטלין", "דמי"]
def context100bp18 : List String := ["וא\"ר", "יוסי", "בר", "חנינא", "ענבים", "העומדות", "ליבצר", "איכא", "בינייהו", "דמר", "סבר", "כבצורות", "דמיין", "ומר", "סבר", "לאו", "כבצורות", "דמיין"]
def context100bp3 : List String := ["אלא", "א\"ר", "הושעיא", "כגון", "שטענו", "עבד", "בכסותו", "ושדה", "בעומריה", "ואכתי", "כסות", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו", "א\"ר", "פפא", "בדיילפי"]
def context100bp17 : List String := ["תדע", "דתנן", "ר\"מ", "אומר", "יש", "דברים.", "שהן", "כקרקע", "ואינן", "כקרקע", "ואין", "חכמים", "מודים", "לו", "כיצד", "י'", "גפנים", "טעונות", "מסרתי", "לך", "והלה", "אומר", "אינן", "אלא", "חמש", "ר\"מ", "מחייב", "וחכ\"א", "כל", "המחובר", "לקרקע", "הרי", "הוא", "כקרקע"]
def words : List String := paragraph10 ++ paragraph19

def direct (slave landIncluded : Bool) := slave || landIncluded
def oath (subjectDirect distinctGoods partialAdmission : Bool) :=
  subjectDirect || (distinctGoods && partialAdmission)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 22).take 2 = ["כדרבי", "הושעיא"]) else
  if p = «rav-sheshet» then decide ((context100bp5.drop 1).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context100bp18.drop 1).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem restricted (land : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context100bp17.drop 28).take 6 = ["כל", "המחובר", "לקרקע", "הרי", "הוא", "כקרקע"] ∧
     (words.drop 13).take 7 = ["דלמא", "אעבד", "הוא", "דנשבעין", "אבל", "אקרקע", "לא"]) ∧
    (direct true land = direct true (!land) ∧ direct false land ≠ direct false (!land)) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem movables (separate admission : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context100bp3.drop 5).take 4 = ["עבד", "בכסותו", "ושדה", "בעומריה"] ∧
     (words.drop 24).take 4 = ["ודקשיא", "לך", "זוקקין", "איצטריך"] ∧
     (words.drop 29).take 8 = ["כסות", "עבד", "כעבד", "דמי", "עומרי", "שדה", "כשדה", "דמי"]) ∧
    (oath false separate admission = true ↔ separate = true ∧ admission = true) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> cases admission <;> decide

end Talmud.PropertyBoundIntoAnOath
