import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:6–9. The first flag marks a rabbinic matter and the second a claim that would take away property. Rav Yehuda in Shmuel’s name and Rav Yehuda bar Ami give the leniencies that show it is rabbinic. The same flags. The path and the eulogy site are the cases named. -/
namespace Talmud.ChildTestimonyLimits
open Catalog

def paragraph6 : List String := ["ושהמקום", "הזה", "בית", "הפרס", "הוא:", "מ\"ט", "בית", "הפרס", "דרבנן", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך", "ורב", "יהודה", "בר", "אמי", "משמיה", "דרב", "יהודה", "אמר", "בית", "הפרס", "שנידש", "טהור", "מאי", "טעמא", "אי", "אפשר", "לעצם", "כשעורה", "שלא", "נידש", "ברגל:"]
def paragraph7 : List String := ["ועד", "כאן", "היינו", "באין", "בשבת:", "קסבר", "תחומין", "דרבנן:"]
def paragraph8 : List String := ["ואין", "נאמן", "לומר", "דרך", "היה", "לפלוני", "במקום", "הזה", "מעמד", "ומספד", "היה", "לפלוני", "במקום", "הזה:", "מאי", "טעמא", "אפוקי", "ממונא", "לא", "מפקינן"]
def paragraph9 : List String := ["תנו", "רבנן", "נאמן", "התינוק", "לומר", "כך", "אמר", "לי", "אבא", "משפחה", "זו", "טהורה", "משפחה", "זו", "טמאה", "טהורה", "וטמאה", "סלקא", "דעתך", "אלא", "משפחה", "זו", "כשרה", "ומשפחה", "זו", "פסולה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev believed (rabbinic monetary : Bool) := rabbinic && !monetary

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ami» then decide ((words.drop 20).take 3 = ["יהודה", "בר", "אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     (words.drop 6).take 3 = ["בית", "הפרס", "דרבנן"]) ∧
    (believed r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     (words.drop 64).take 4 = ["אפוקי", "ממונא", "לא", "מפקינן"]) ∧
    (believed r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ChildTestimonyLimits
