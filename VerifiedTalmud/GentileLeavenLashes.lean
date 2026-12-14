import VerifiedTalmud.Catalog
/-! 29a:7. A true flag selects Rava’s opinion and a false flag Rav Aḥa bar Yaakov’s. Both interpret the same view about leaven of a gentile after Passover. -/
namespace Talmud.GentileLeavenLashes
open Catalog

def words : List String := ["ואזדו", "לטעמייהו", "דאיתמר", "האוכל", "שאור", "של", "נכרי", "שעבר", "עליו", "הפסח", "לדברי", "ר'", "יהודה", "רבא", "אמר", "לוקה", "ורב", "אחא", "בר", "יעקב", "אמר", "אינו", "לוקה"]

abbrev lashes (rava : Bool) := rava

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 3 = ["רבא", "אמר", "לוקה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 17).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 3 = ["רבא", "אמר", "לוקה"]) ∧
    (lashes r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 7 = ["ורב", "אחא", "בר", "יעקב", "אמר", "אינו", "לוקה"]) ∧
    (lashes a ≠ lashes b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GentileLeavenLashes
