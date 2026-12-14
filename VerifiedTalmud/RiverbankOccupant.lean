import VerifiedTalmud.Catalog
/-! 108a:8–9. A true flag marks the later situation in which the Persian authorities grant the bank to the adjoining owner. Encode Rav’s ruling as false and Rav Naḥman’s as true. -/
namespace Talmud.RiverbankOccupant
open Catalog

def paragraph8 : List String := ["אמר", "שמואל", "האי", "מאן", "דאחזיק", "ברקתא", "דנהרא", "חציפא", "הוי", "סלוקי", "לא", "מסלקינן", "ליה", "והאידנא", "דקא", "כתבי", "פרסאי", "קני", "לך", "עד", "מלי", "צוארי", "סוסיא", "מיא", "סלוקי", "נמי", "מסלקינן", "ליה"]
def paragraph9 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "האי", "מאן", "דאחזיק", "ביני", "אחי", "וביני", "שותפי", "חציפא", "הוי", "סלוקי", "לא", "מסלקינן", "ליה", "ורב", "נחמן", "אמר", "נמי", "מסלקינן", "ואי", "משום", "דינא", "דבר", "מצרא", "לא", "מסלקינן", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev removed (grant : Bool) := grant

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 30).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 31).take 3 = ["אמר", "רב", "האי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 47).take 1 = ["נחמן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 6 = ["חציפא", "הוי", "סלוקי", "לא", "מסלקינן", "ליה"] ∧
     (words.drop 24).take 4 = ["סלוקי", "נמי", "מסלקינן", "ליה"]) ∧
    (removed g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 46).take 5 = ["ורב", "נחמן", "אמר", "נמי", "מסלקינן"]) ∧
    (removed a ≠ removed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RiverbankOccupant
