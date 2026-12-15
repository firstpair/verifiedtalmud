import VerifiedTalmud.Catalog
/-! 24b:5. Restrict the model to the stated incidental removal of hair and track whether it leaves its place. Read likewise as extending the same limited permission to inspecting a possible blemish. -/
namespace Talmud.FirstbornHairAndInspection
open Catalog

def words : List String := ["מתני׳", "רבי", "יוסי", "בן", "המשולם", "אומר", "השוחט", "את", "הבכור", "עושה", "מקום", "בקופיץ", "מיכן", "ומיכן", "ותולש", "את", "השער", "ובלבד", "שלא", "יזיזנו", "ממקומו", "וכן", "תולש", "את", "השער", "לראות", "מקום", "מום:"]

abbrev coveredCase (preparation inspection displaced : Bool) := (preparation || inspection) && !displaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 1).take 5 = ["רבי", "יוסי", "בן", "המשולם", "אומר"] ∧
     (words.drop 14).take 7 = ["ותולש", "את", "השער", "ובלבד", "שלא", "יזיזנו", "ממקומו"]) ∧
    (coveredCase true false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 21).take 7 = ["וכן", "תולש", "את", "השער", "לראות", "מקום", "מום:"]) ∧
    (coveredCase false true d = coveredCase true false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FirstbornHairAndInspection
