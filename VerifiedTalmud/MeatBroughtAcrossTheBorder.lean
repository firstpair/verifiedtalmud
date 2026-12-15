import VerifiedTalmud.Catalog
/-! 17a:11. Assume the former permission described by the aligned commentary. Leave open whether earlier stocks retain their status. Model origin and time of use separately. Both readings deny extending the earlier permission to new stock. -/
namespace Talmud.MeatBroughtAcrossTheBorder
open Catalog

def words : List String := ["בעי", "רבי", "ירמיה", "אברי", "בשר", "נחירה", "שהכניסו", "ישראל", "עמהן", "לארץ", "מהו"]

abbrev permitted (grandfather beforeEntry usedAfter : Bool) := beforeEntry && (!usedAfter || grandfather)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 7 = ["אברי", "בשר", "נחירה", "שהכניסו", "ישראל", "עמהן", "לארץ"]) ∧
    (permitted g true true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b u : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 5 = ["שהכניסו", "ישראל", "עמהן", "לארץ", "מהו"]) ∧
    (permitted true b u ≠ permitted false b u ↔ b = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

end Talmud.MeatBroughtAcrossTheBorder
