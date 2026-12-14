import VerifiedTalmud.Catalog
/-! 57b:20–21. Flags: the stain is below the belt, it is on her flesh, and special circumstances explain it. Normally a stain below the belt renders her impure and one above it on her flesh does not. There blood on her flesh came from her body and blood on her garment came from outside. -/
namespace Talmud.StainAfterTheButchersMarket
open Catalog

def paragraph20 : List String := ["ה\"ד", "אי", "מחגור", "ולמטה", "על", "חלוקה", "אמאי", "טהור", "והא", "תנן", "מן", "החגור", "ולמטה", "טמא", "ואי", "מחגור", "ולמעלה", "על", "בשרה", "אמאי", "טמא", "והתנן", "ראתה", "דם", "על", "בשרה", "שלא", "כנגד", "בית", "התורפה", "טהורה"]
def paragraph21 : List String := ["אב\"א", "מחגור", "ולמטה", "ואב\"א", "מחגור", "ולמעלה", "אי", "בעית", "אימא", "מחגור", "ולמטה", "כגון", "שעברה", "בשוק", "של", "טבחים", "על", "בשרה", "מגופה", "אתאי", "דאי", "מעלמא", "אתאי", "על", "חלוקה", "מיבעי", "ליה", "אשתכוחי", "על", "חלוקה", "מעלמא", "אתא", "דאי", "מגופה", "אתא", "על", "בשרה", "מיבעי", "ליה", "אשתכוחי"]

def words : List String := paragraph20 ++ paragraph21
abbrev ruling (belowBelt onFlesh special : Bool) : Bool := if special then onFlesh else belowBelt

theorem textualCase  :
    ((words.drop 10).take 4 = ["מן", "החגור", "ולמטה", "טמא"]) ∧
    (ruling true false false = true ∧ ruling false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 5 = ["כגון", "שעברה", "בשוק", "של", "טבחים"]) ∧
    (ruling true false true = false ∧ ruling true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainAfterTheButchersMarket
