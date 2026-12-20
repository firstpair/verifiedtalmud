import VerifiedTalmud.Catalog
/-! 57b:7, 57b:16. Assume for the counterargument that only an unarmed thief pays double. Rabbi Meir’s unpaid renter could escape by oath for ordinary theft. Even on Rabbi Yehuda’s paid reading Rabbi Zeira separates the armed claim from the unarmed discovery. The transition introduces the next page’s reading of Rav. Cushioning the fall adds a source of benefit beside eating. Its inclusion leaves payment for eating in place. -/
namespace Talmud.TheRenterAndTheCushionedFall
open Catalog

def paragraph7 : List String := ["לימא", "מסייע", "ליה", "השוכר", "פרה", "מחבירו", "ונגנבה", "ואמר", "הלה", "הריני", "משלם", "ואיני", "נשבע", "ואח\"כ", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "לשוכר"]
def paragraph16 : List String := ["אלא"]
def context57bp8 : List String := ["סברוה", "כרבי", "יהודה", "דאמר", "שוכר", "כנושא", "שכר", "דמי", "ומדקתני", "ואמר", "הריני", "משלם", "ואיני", "נשבע", "מכלל", "דאי", "בעי", "פטר", "ליה", "נפשיה", "בשבועה"]
def context57bp10 : List String := ["אמרי", "מי", "סברת", "כר\"י", "דאמר", "שוכר", "כנושא", "שכר", "דמי", "דלמא", "כר\"מ", "ס\"ל", "דאמר", "שוכר", "כשומר", "חנם", "דמי"]
def context57bp12 : List String := ["רבי", "זירא", "אמר", "הכא", "במאי", "עסקינן", "בטוען", "טענת", "לסטים", "מזויין", "ונמצא", "לסטים", "שאינו", "מזויין:"]
def context57bp13 : List String := ["נפלה", "לגינה", "ונהנית", "משלמת", "מה", "שנהנית:", "אמר", "רב", "בנחבטה"]
def context57bp9 : List String := ["ה\"ד", "כגון", "דקא", "טעין", "טענת", "לסטים", "מזויין", "וקתני", "ואח\"כ", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "לשוכר", "ש\"מ", "לסטים", "מזויין", "גנב", "הוא"]
def context58ap1 : List String := ["לא", "מבעיא", "קאמר", "לא", "מבעיא", "אכלה", "דמשלמת", "מה", "שנהנית", "אבל", "נחבטה", "אימא", "מבריח", "ארי", "מנכסי", "חבירו", "הוא", "ומה", "שנהנית", "נמי", "לא", "משלם", "קמ\"ל"]
def context57bp15 : List String := ["אמרי", "הכי", "השתא", "אימור", "דאמר", "רב", "התם", "היה", "לה", "שלא", "תאכל", "היכא", "דאיתזקא", "היא", "דמצי", "א\"ל", "מריה", "דפירי", "לא", "משלמנא", "היה", "לה", "שלא", "תאכל", "לאזוקי", "היא", "אחריני", "דפטירה", "לשלומי", "מי", "אמר"]
def words : List String := paragraph7 ++ paragraph16

def possible (paid claimedArmed actualArmed : Bool) := (!paid || claimedArmed) && !actualArmed
def benefited (ate cushioned : Bool) := ate || cushioned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context57bp8.drop 1).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((context57bp10.drop 10).take 1 = ["כר\"מ"]) else
  if p = «rav-zera» then decide ((context57bp12.drop 0).take 3 = ["רבי", "זירא", "אמר"]) else
  if p = «rav» then decide ((context57bp13.drop 6).take 2 = ["אמר", "רב"]) else
  false

theorem renter (paid : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-zera» = true ∧
     (context57bp9.drop 15).take 5 = ["ש\"מ", "לסטים", "מזויין", "גנב", "הוא"] ∧
     (words.drop 7).take 6 = ["ואמר", "הלה", "הריני", "משלם", "ואיני", "נשבע"] ∧
     (words.drop 16).take 4 = ["משלם", "תשלומי", "כפל", "לשוכר"]) ∧
    (possible paid true false = true ∧ (possible paid false false = true ↔ paid = false) ∧ possible paid true true = false) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

theorem transition (cushioned : Bool) :
    (inPassage «rav» = true ∧
     (context58ap1.drop 3).take 8 = ["לא", "מבעיא", "אכלה", "דמשלמת", "מה", "שנהנית", "אבל", "נחבטה"] ∧
     (context57bp15.drop 24).take 7 = ["לאזוקי", "היא", "אחריני", "דפטירה", "לשלומי", "מי", "אמר"] ∧
     (words.drop 20).take 1 = ["אלא"]) ∧
    (benefited true cushioned = true ∧ benefited false cushioned = cushioned) := by
  refine ⟨by decide, ?_⟩
  cases cushioned <;> decide

end Talmud.TheRenterAndTheCushionedFall
