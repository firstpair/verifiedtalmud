import VerifiedTalmud.Catalog
/-! 37b:3–4. A true flag marks the view that a seller sells generously. This holds even for Rav Zevid, who denies land in the case of two buyers. On the Rabbis’ view a seller sells sparingly, even for Rav Pappa, who grants land in the case of two buyers. -/
namespace Talmud.TreesSoldLandKept
open Catalog

def paragraph3 : List String := ["לר\"ע", "אית", "ליה", "ואפילו", "לרב", "זביד", "דאמר", "אין", "לו", "ה\"מ", "גבי", "שני", "לקוחות", "דא\"ל", "כי", "היכי", "דלדידי", "לית", "לי", "באילנות", "לדידך", "נמי", "לית", "לך", "בקרקע", "אבל", "הכא", "מוכר", "בעין", "יפה", "מוכר"]
def paragraph4 : List String := ["לרבנן", "לית", "ליה", "ואפילו", "לרב", "פפא", "דאמר", "יש", "לו", "ה\"מ", "גבי", "שני", "לקוחות", "דא\"ל", "כי", "היכי", "דלדידך", "זבין", "בעין", "יפה", "לדידי", "נמי", "זבין", "בעין", "יפה", "אבל", "הכא", "מוכר", "בעין", "רעה", "מוכר"]

def words : List String := paragraph3 ++ paragraph4
abbrev buyerHasLand (generousSale : Bool) := generousSale

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 5).take 1 = ["זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 1 = ["פפא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 6 = ["אבל", "הכא", "מוכר", "בעין", "יפה", "מוכר"]) ∧
    (buyerHasLand true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 56).take 6 = ["אבל", "הכא", "מוכר", "בעין", "רעה", "מוכר"]) ∧
    (buyerHasLand g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TreesSoldLandKept
