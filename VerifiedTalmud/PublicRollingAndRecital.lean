import VerifiedTalmud.Catalog
/-! 41a:9. Rav Huna bar Yehuda reports Rav Sheshet. In the proposed use of the same scroll a distant passage requires rolling. Isolate that objection to the suggested reading. Compare the proposed reading and recitation under both changes of setting. No conclusion about other constraints on reading by heart follows. -/
namespace Talmud.PublicRollingAndRecital
open Catalog

def words : List String := ["ובעשור", "שבחומש", "הפקודים", "קורא", "על", "פה", "וליכרכיה", "לספר", "וליקרי", "א\"ר", "הונא", "בר", "יהודה", "א\"ר", "ששת", "לפי", "שאין", "גוללין", "ס\"ת", "בצבור"]

def passesRollingRule (assembly distant fromScroll : Bool) :=
  !(assembly && distant && fromScroll)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 9).take 4 = ["א\"ר", "הונא", "בר", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["א\"ר", "ששת"]) else
  false

theorem textualCase (readText : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 6 = ["ובעשור", "שבחומש", "הפקודים", "קורא", "על", "פה"] ∧
     (words.drop 6).take 3 = ["וליכרכיה", "לספר", "וליקרי"]) ∧
    (passesRollingRule true true readText = true ↔ readText = false) := by
  refine ⟨by decide, ?_⟩
  cases readText <;> decide

theorem consequence (assembled distant : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 5 = ["לפי", "שאין", "גוללין", "ס\"ת", "בצבור"]) ∧
    (passesRollingRule assembled distant true ≠ passesRollingRule assembled distant false ↔ assembled = true ∧ distant = true) := by
  refine ⟨by decide, ?_⟩
  cases assembled <;> cases distant <;> decide

end Talmud.PublicRollingAndRecital
