import VerifiedTalmud.Catalog
/-! 125b:7. The flags record designation in thought and a physical act of preparation. An act matters only where no designation in thought was made. -/
namespace Talmud.StonesDesignatedByThought
open Catalog

def words : List String := ["ואזדו", "לטעמייהו", "דכי", "אתא", "רב", "דימי", "א\"ר", "חנינא", "ואמרי", "לה", "א\"ר", "זירא", "א\"ר", "חנינא", "פעם", "אחת", "הלך", "רבי", "למקום", "אחד", "ומצא", "נדבך", "של", "אבנים", "ואמר", "לתלמידיו", "צאו", "וחשבו", "כדי", "שנשב", "עליהן", "למחר", "ולא", "הצריכן", "רבי", "למעשה"]

abbrev usable (thought act : Bool) := thought || act

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 5).take 1 = ["דימי"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 1 = ["זירא"]) else
  if p = «rabi» then decide ((words.drop 16).take 2 = ["הלך", "רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 6 = ["צאו", "וחשבו", "כדי", "שנשב", "עליהן", "למחר"]) ∧
    (usable true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 4 = ["ולא", "הצריכן", "רבי", "למעשה"]) ∧
    (usable t true ≠ usable t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.StonesDesignatedByThought
