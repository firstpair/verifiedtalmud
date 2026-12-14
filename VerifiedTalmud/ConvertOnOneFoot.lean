import VerifiedTalmud.Catalog
/-! 31a:6. Shammai pushed him away with a builder’s cubit; Hillel converted him. “What is hateful to you, do not do to your fellow”: that is the whole Torah, and the rest is its commentary, “go and learn”. The flags mark the principle and the study of its commentary. -/
namespace Talmud.ConvertOnOneFoot
open Catalog

def words : List String := ["שוב", "מעשה", "בנכרי", "אחד", "שבא", "לפני", "שמאי", "א\"ל", "גיירני", "ע\"מ", "שתלמדני", "כל", "התורה", "כולה", "כשאני", "עומד", "על", "רגל", "אחת", "דחפו", "באמת", "הבנין", "שבידו", "בא", "לפני", "הלל", "גייריה", "אמר", "לו", "דעלך", "סני", "לחברך", "לא", "תעביד", "זו", "היא", "כל", "התורה", "כולה", "ואידך", "פירושה", "הוא", "זיל", "גמור."]

abbrev accepted (p : Person) : Bool := decide (p = «hillel»)
abbrev wholeTorah (principle commentary : Bool) : Bool := principle && commentary

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 4).take 3 = ["שבא", "לפני", "שמאי"]) else
  if p = «hillel» then decide ((words.drop 23).take 3 = ["בא", "לפני", "הלל"]) else
  false

theorem textualCase  :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 19).take 8 = ["דחפו", "באמת", "הבנין", "שבידו", "בא", "לפני", "הלל", "גייריה"]) ∧
    (accepted «hillel» = true ∧ accepted «shammai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p c : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 29).take 13 = ["דעלך", "סני", "לחברך", "לא", "תעביד", "זו", "היא", "כל", "התורה", "כולה", "ואידך", "פירושה", "הוא"]) ∧
    (wholeTorah p c = true ↔ (p = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ConvertOnOneFoot
