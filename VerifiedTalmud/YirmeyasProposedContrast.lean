import VerifiedTalmud.Catalog
/-! 20a:4. Assume validity for slaughter. His contrast requires invalidity for the other rite. The ruling is attributed to the sons. Their father is named in the kinship expression. -/
namespace Talmud.YirmeyasProposedContrast
open Catalog

def words : List String := ["אלא", "א\"ר", "ירמיה", "למעוטי", "מוליך", "ומביא", "הניחא", "למ\"ד", "מוליך", "ומביא", "במליקה", "פסול", "אלא", "למ\"ד", "כשר", "מאי", "איכא", "למימר", "בני", "ר'", "חייא", "סברי", "לה", "כמ\"ד", "מוליך", "ומביא", "במליקה", "פסול"]

abbrev contrast570 (slaughter pinching : Bool) := slaughter && !pinching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 5 = ["א\"ר", "ירמיה", "למעוטי", "מוליך", "ומביא"]) ∧
    (contrast570 true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 18).take 10 = ["בני", "ר'", "חייא", "סברי", "לה", "כמ\"ד", "מוליך", "ומביא", "במליקה", "פסול"]) ∧
    (contrast570 true false = true ∧ contrast570 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyasProposedContrast
