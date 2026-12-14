import VerifiedTalmud.Catalog
/-! 90a:3–5. The age is counted in days, and the limit given is forty. A candidate must have a root, since borit is subject to the Sabbatical year, and must not be listed beside borit as a separate item. The final answer treats the listed aloe as a second kind. -/
namespace Talmud.UrineAgeAndBorit
open Catalog

def paragraph3 : List String := ["מי", "רגלים:", "תנא", "מי", "רגלים", "עד", "בן", "מ'", "יום:", "נתר:", "תנא", "נתר", "אלכסנדרית", "ולא", "נתר", "אנפנטרין:", "בורית:", "אמר", "רב", "יהודה", "זה", "חול", "והתניא", "הבורית", "והחול", "אלא", "מאי", "בורית", "כבריתא"]
def paragraph4 : List String := ["מיתיבי", "הוסיפו", "עליהן", "החלביצין", "והלעינון", "והבורית", "והאהל", "ואי", "ס\"ד", "כבריתא", "כבריתא", "מי", "איתא", "בשביעית", "(והתנן)", "זה", "הכלל", "כל", "שיש", "לו", "עיקר", "יש", "לו", "שביעית", "ושאין", "לו", "עיקר", "אין", "לו", "שביעית", "אלא", "מאי", "בורית", "אהלא", "והתניא", "והבורית", "ואהלא", "(אלא)", "תרי", "גווני", "אהלא:"]
def paragraph5 : List String := ["קימוליא:", "אמר", "רב", "יהודה", "שלוף", "דוץ:", "אשלג", "אמר", "שמואל", "שאילתינהו", "לכל", "נחותי", "ימא", "ואמרו", "לי", "שונאנה", "שמיה", "ומשתכח", "בנוקבא", "דמרגניתא", "ומפקי", "ליה", "ברמצא", "דפרזלא:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev usableUrine (days : Nat) : Bool := days ≤ 40
abbrev boritCanBe (hasRoot listedBeside : Bool) := hasRoot && !listedBeside

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 78).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["תנא", "מי", "רגלים", "עד", "בן"]) ∧
    (usableUrine 40 = true ∧ usableUrine 41 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 46).take 7 = ["כל", "שיש", "לו", "עיקר", "יש", "לו", "שביעית"]) ∧
    (boritCanBe r l = true ↔ r = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.UrineAgeAndBorit
