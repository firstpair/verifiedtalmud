import VerifiedTalmud.Catalog
/-! 56b:1–2. Rabbi Yehuda’s, so harvesting must be removed from the list. The first flag is that only trunks were consecrated; the second that the branches grew later. Our fathers consecrated only the trunks, and the branches are later growth. The first flag is that only trunks were consecrated; the second that the branches grew later. -/
namespace Talmud.ReprimandedAndDidNotReprimand
open Catalog

def paragraph1 : List String := ["מאן", "שמעת", "ליה", "דאמר", "מיחו", "ולא", "מיחו", "רבי", "יהודה", "וקתני", "קוצרין", "ברצון", "חכמים", "וליטעמיך", "הני", "ארבעה", "הוה", "אלא", "סמי", "מיכן", "קצירה:"]
def paragraph2 : List String := ["ומתירין", "גמזיות", "של", "הקדש", "של", "חרוב", "ושל", "שקמה", "אמרו", "אבותינו", "לא", "הקדישו", "אלא", "קורות", "ואנו", "נתיר", "גמזיות", "של", "הקדש", "של", "חרוב", "ושל", "שקמה", "ובגידולין", "הבאין", "לאחר", "מכאן", "עסקינן", "וסברי", "לה", "כמ\"ד", "אין", "מעילה", "בגידולין", "ורבנן", "סברי", "נהי", "דמעילה", "ליכא", "איסורא", "מיהא", "איכא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitBranches (onlyTrunks laterGrowth : Bool) : Bool := onlyTrunks && laterGrowth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["מיחו", "ולא", "מיחו", "רבי", "יהודה"]) ∧
    (permitBranches true true = true ∧ permitBranches false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["לא", "הקדישו", "אלא", "קורות"]) ∧
    (permitBranches t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReprimandedAndDidNotReprimand
