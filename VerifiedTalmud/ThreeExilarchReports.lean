import VerifiedTalmud.Catalog
/-! 55a:3–4. Count the law of the kingdom, Persian tenancy and land sold for the land tax. A true flag marks the land tax and a false flag the poll tax. -/
namespace Talmud.ThreeExilarchReports
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "הני", "תלת", "מילי", "אישתעי", "לי", "עוקבן", "בר", "נחמיה", "ריש", "גלותא", "משמיה", "דשמואל", "דינא", "דמלכותא", "דינא", "ואריסותא", "דפרסאי", "עד", "מ'", "שנין", "והני", "זהרורי", "דזבין", "ארעא", "לטסקא", "זבינהו", "זביני"]
def paragraph4 : List String := ["וה\"מ", "לטסקא", "אבל", "לכרגא", "לא", "מאי", "טעמא", "כרגא", "אקרקף", "דגברי", "מנח", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אפילו", "שערי", "דכדא", "משתעבדי", "לכרגא"]

def words : List String := paragraph3 ++ paragraph4
abbrev saleStands (landTax : Bool) := landTax

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["דשמואל"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 41).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 2).take 3 = ["הני", "תלת", "מילי"]) ∧
    (n = 1 + 1 + 1 → n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 30).take 4 = ["לטסקא", "אבל", "לכרגא", "לא"]) ∧
    (saleStands t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThreeExilarchReports
