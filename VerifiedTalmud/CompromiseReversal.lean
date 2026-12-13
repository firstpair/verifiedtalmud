import VerifiedTalmud.Catalog
/-! 6a:9. TEXT Keep Ashi’s inference distinct from the final, anonymous ruling. -/
namespace Talmud.CompromiseReversal
open Catalog

def words : List String := ["אמר", "רב", "אשי", "ש\"מ", "פשרה", "אינה", "צריכה", "קנין", "דאי", "סלקא", "דעתך", "צריכה", "קנין", "למ\"ד", "צריכה", "תלתא", "ל\"ל", "תסגי", "בתרי", "וליקני", "מיניה", "והלכתא", "פשרה", "צריכה", "קנין"]

def proposal := (words.drop 4).take 4
def ruling := words.drop 22
def attributed (p : Person) := p = «rav-ashi» ∧ words[2]? = some "אשי" ∧ words[3]? = some "ש\"מ"

theorem removeNegation : attributed «rav-ashi» ∧ proposal = ["פשרה","אינה","צריכה","קנין"] ∧
    proposal.erase "אינה" = ruling := by unfold attributed; decide

theorem contrast : attributed «rav-ashi» ∧ words[21]? = some "והלכתא" ∧
    "אינה" ∈ proposal ∧ "אינה" ∉ ruling ∧ ruling.length + 1 = proposal.length := by
  unfold attributed; decide

end Talmud.CompromiseReversal
