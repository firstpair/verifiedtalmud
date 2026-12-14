import VerifiedTalmud.Catalog
/-! 74a:5–6. The first flag marks that he is believed about the firstborn. The second marks Rabbi Yehuda’s extension, which the Sages reject. Rabban Gamliel and Rabbi Eliezer believe her and Rabbi Yehoshua does not. Rabbi Eliezer’s name is abbreviated and he is not linked. -/
namespace Talmud.TrustedAboutASon
open Catalog

def paragraph5 : List String := ["מכאן", "א\"ר", "יהודה", "נאמן", "אדם", "לומר", "זה", "בני", "בכור", "וכשם", "שנאמן", "לומר", "זה", "בני", "בכור", "כך", "נאמן", "לומר", "זה", "בן", "גרושה", "וזה", "בן", "חלוצה", "וחכמים", "אומרים", "אינו", "נאמן"]
def paragraph6 : List String := ["אבא", "שאול", "היה", "קורא", "לשתוקי", "בדוקי", "מאי", "בדוקי", "אילימא", "שבודקין", "את", "אמו", "ואומרת", "לכשר", "נבעלתי", "נאמנת", "כמאן", "כרבן", "גמליאל", "תנינא", "חדא", "זימנא", "דתנן", "היתה", "מעוברת", "ואמרו", "לה", "מה", "טיבו", "של", "עובר", "זה", "אמרה", "להם", "מאיש", "פלוני", "וכהן", "הוא", "רבן", "גמליאל", "ור'", "אליעזר", "אומרים", "נאמנת", "ורבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "גמליאל"]

def words : List String := paragraph5 ++ paragraph6
abbrev trusted (aboutFirstborn yehudaView : Bool) := aboutFirstborn && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["יהודה", "נאמן"]) else
  if p = «abba-shaul» then decide ((words.drop 28).take 2 = ["אבא", "שאול"]) else
  if p = «rabban-gamliel» then decide ((words.drop 66).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 72).take 2 = ["ורבי", "יהושע"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 80).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 83).take 1 = ["שמואל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 9 = ["כך", "נאמן", "לומר", "זה", "בן", "גרושה", "וזה", "בן", "חלוצה"]) ∧
    (trusted true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (g e j : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 66).take 2 = ["רבן", "גמליאל"] ∧
     (words.drop 72).take 7 = ["ורבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין"]) ∧
    (g = 1 → e = 1 → j = 1 → g + e = j + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TrustedAboutASon
