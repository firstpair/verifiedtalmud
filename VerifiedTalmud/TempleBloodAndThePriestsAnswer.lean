import VerifiedTalmud.Catalog
/-! 16b:4, 16b:7, 16b:10. Exhibit the distinction with a rabbinic sanction alone. The answer explicitly sets aside Yose ben Yoezer’s position. Rav Pappa supplies impurity of a handful as an alternative. Treat either example as enough to illustrate impurity of the sacred item. For Haggai’s question take sacred food through degree four as impure. The dividing pair for the answer no is precisely Rav’s fourth and Shmuel’s fifth. -/
namespace Talmud.TempleBloodAndThePriestsAnswer
open Catalog

def paragraph4 : List String := ["תא", "שמע", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה", "מדרבנן", "ודלא", "כר'", "יוסי", "בן", "יועזר", "איש", "צרידה"]
def paragraph7 : List String := ["ת\"ש", "(שמות", "כח,", "לח)", "ונשא", "אהרן", "את", "עון", "הקדשים"]
def paragraph10 : List String := ["תא", "שמע", "(חגי", "ב,", "יב)", "הן", "ישא", "איש", "בשר", "קדש", "בכנף", "בגדו", "ונגע", "בכנפו", "אל", "הלחם", "ואל", "הנזיד", "ואל", "היין", "ואל", "שמן", "ואל", "כל", "מאכל", "היקדש", "ויענו", "הכהנים", "ויאמרו", "לא", "(יקדש)"]
def context16bp9 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בציבור", "מאי", "לאו", "טומאת", "דם", "אמר", "רב", "פפא", "לא", "טומאת", "קמצים"]
def context17ap1 : List String := ["ואמר", "רב", "אישתבש", "כהני", "מידי", "הוא", "טעמא", "אלא", "לרב", "רב", "משקי", "בית", "מטבחיא", "תני", "אבל", "משקי", "בי", "מדבחיא", "מטמא"]
def context17ap4 : List String := ["ושמואל", "אמר", "לא", "אישתבש", "כהני", "חמישי", "בקדש", "בעא", "מינייהו", "ואמרו", "ליה", "טהור"]
def context17ap3 : List String := ["רב", "אמר", "אישתבש", "כהני", "רביעי", "בקדש", "בעא", "מינייהו", "ואמרו", "ליה", "טהור"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph10

def acceptedBlood (decree intentional : Bool) := !(decree && intentional)
def coveredSin (blood handful : Bool) := blood || handful
def correctNo (degree : Nat) := decide (4 < degree)

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 13).take 5 = ["יוסי", "בן", "יועזר", "איש", "צרידה"]) else
  if p = «aaron» then decide ((words.drop 23).take 1 = ["אהרן"]) else
  if p = «rav-pappa» then decide ((context16bp9.drop 13).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «haggai» then decide ((words.drop 29).take 3 = ["(חגי", "ב,", "יב)"]) else
  if p = «rav» then decide ((context17ap1.drop 0).take 4 = ["ואמר", "רב", "אישתבש", "כהני"]) else
  if p = «shmuel-(amora)» then decide ((context17ap4.drop 0).take 5 = ["ושמואל", "אמר", "לא", "אישתבש", "כהני"]) else
  false

theorem penalty (d : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 5).take 6 = ["בשוגג", "הורצה", "במזיד", "לא", "הורצה", "מדרבנן"]) ∧
    (acceptedBlood d false ≠ acceptedBlood d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem otherBearer :
    (inPassage «aaron» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 5 = ["ונשא", "אהרן", "את", "עון", "הקדשים"]) ∧
    (coveredSin false true = coveredSin true false ∧ coveredSin false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoReadings (n : Nat) :
    (inPassage «haggai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context17ap3.drop 4).take 4 = ["רביעי", "בקדש", "בעא", "מינייהו"] ∧
     (context17ap4.drop 5).take 4 = ["חמישי", "בקדש", "בעא", "מינייהו"] ∧
     (words.drop 53).take 4 = ["ויענו", "הכהנים", "ויאמרו", "לא"]) ∧
    (correctNo n ≠ correctNo (n+1) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [correctNo] <;> omega

end Talmud.TempleBloodAndThePriestsAnswer
