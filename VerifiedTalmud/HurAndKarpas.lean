import VerifiedTalmud.Catalog
/-! 12a:12. Code perforated work as 1 and fine white wool as 2. He reads it as cushions (karim) of striped cloth (pasim). -/
namespace Talmud.HurAndKarpas
open Catalog

def words : List String := ["(שם,", "ו)", "חור", "כרפס", "ותכלת", "מאי", "חור", "רב", "אמר", "חרי", "חרי", "ושמואל", "אמר", "מילת", "לבנה", "הציע", "להם", "כרפס", "אמר", "ר'", "יוסי", "בר", "חנינא", "כרים", "של", "פסים"]

abbrev hur (shmuelView : Bool) (lace whiteWool : Nat) : Nat := if shmuelView then whiteWool else lace

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["ושמואל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 20).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 8 = ["רב", "אמר", "חרי", "חרי", "ושמואל", "אמר", "מילת", "לבנה"]) ∧
    (hur false 1 2 = 1 ∧ hur true 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k p : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 23).take 3 = ["כרים", "של", "פסים"]) ∧
    (k = 1 → p = 1 → k + p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HurAndKarpas
