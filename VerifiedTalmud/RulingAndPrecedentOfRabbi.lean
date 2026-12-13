import VerifiedTalmud.Catalog
/-! 7a:10. The stricter test adds just a perforation without majority severance to Rabbi’s stated threshold. The reported stringent ruling and Rav Huna’s rejection of it as the general standard can give the same outcome whenever there is majority severance or no perforation. -/
namespace Talmud.RulingAndPrecedentOfRabbi
open Catalog

def words : List String := ["ואי", "נמי", "כי", "הא", "דתניא", "חוט", "השדרה", "שנפסק", "ברובו", "דברי", "רבי", "ר'", "יעקב", "אומר", "אפי'", "ניקב", "הורה", "רבי", "כר'", "יעקב", "אמר", "רב", "הונא", "אין", "הלכה", "כר'", "יעקב"]

def strictTest (majority puncture : Bool) := majority || puncture

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["דברי", "רבי"]) else
  if p = «rav-huna» then decide ((words.drop 21).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["חוט", "השדרה", "שנפסק", "ברובו", "דברי", "רבי"] ∧
     (words.drop 12).take 4 = ["יעקב", "אומר", "אפי'", "ניקב"]) ∧
    (strictTest m p ≠ m ↔ m = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 16).take 4 = ["הורה", "רבי", "כר'", "יעקב"] ∧
     (words.drop 20).take 7 = ["אמר", "רב", "הונא", "אין", "הלכה", "כר'", "יעקב"]) ∧
    (strictTest m p = m ↔ m = true ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.RulingAndPrecedentOfRabbi
