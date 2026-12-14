import VerifiedTalmud.Catalog
/-! 71b:5–8. Rav Yehuda’s ground is ignorance about the bride’s family. Ulla’s retort raises the same doubt about one’s own. The first flag is the conduct named by Rabbi Yose son of Rabbi Ḥanina, which Rabbi Abahu rejects as the reason. The second is the conduct he names instead. -/
namespace Talmud.UllaLineageRetort
open Catalog

def paragraph5 : List String := ["עולא", "איקלע", "לפומבדיתא", "לבי", "רב", "יהודה", "חזייה", "לרב", "יצחק", "בריה", "דרב", "יהודה", "דגדל", "ולא", "נסיב", "א\"ל", "מאי", "טעמא", "לא", "קא", "מנסיב", "ליה", "מר", "איתתא", "לבריה", "א\"ל", "מי", "ידענא", "מהיכא", "אנסיב", "אמר", "ליה", "אטו", "אנן", "מי", "ידעינן", "מהיכא", "קאתינן", "דילמא", "מהנך", "דכתיב", "(איכה", "ה,", "יא)", "נשים", "בציון", "ענו", "בתולות", "בערי", "יהודה"]
def paragraph6 : List String := ["וכי", "תימא", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר", "ודילמא", "מהנך", "דכתיב", "בהו", "(עמוס", "ו,", "ד)", "השוכבים", "על", "מטות", "שן", "וסרוחים", "על", "ערסותם", "ואמר", "רבי", "יוסי", "בר'", "חנינא", "אלו", "בני", "אדם", "המשתינים", "מים", "בפני", "מטותיהם", "ערומים"]
def paragraph7 : List String := ["ומגדף", "בה", "ר'", "אבהו", "א\"ה", "היינו", "דכתיב", "(עמוס", "ו,", "ז)", "לכן", "עתה", "יגלו", "בראש", "גולים", "משום", "דמשתינים", "מים", "בפני", "מטותיהם", "ערומים", "יגלו", "בראש", "גולים"]
def paragraph8 : List String := ["אלא", "אמר", "ר'", "אבהו", "אלו", "בני", "אדם", "שאוכלין", "ושותין", "זה", "עם", "זה", "ומדביקין", "מטותיהם", "זו", "בזו", "ומחליפין", "נשותיהם", "זה", "לזה", "ומסריחים", "ערסותם", "בשכבת", "זרע", "שאינה", "שלהם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev hesitates (_ownKnown otherKnown : Bool) := !otherKnown
abbrev exiled (_immodest exchange : Bool) := exchange

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["לבי", "רב", "יהודה"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 8).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 77).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 91).take 1 = ["אבהו"]) else
  false

theorem textualCase (o k : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 4 = ["מי", "ידענא", "מהיכא", "אנסיב"] ∧
     (words.drop 32).take 6 = ["אטו", "אנן", "מי", "ידעינן", "מהיכא", "קאתינן"]) ∧
    (hesitates o k = hesitates (!o) k) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases k <;> decide

theorem consequence (i e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 83).take 5 = ["המשתינים", "מים", "בפני", "מטותיהם", "ערומים"] ∧
     (words.drop 128).take 4 = ["ומחליפין", "נשותיהם", "זה", "לזה"]) ∧
    (exiled i e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.UllaLineageRetort
