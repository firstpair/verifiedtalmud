import VerifiedTalmud.Catalog
/-! 35b:9–10. The flags mark a rule requiring detail and the vower cutting his account short. Then the sage would annul only what he heard while the vower treats the whole vow as annulled. The flags mark a vow detailed to the sage and a vow whose purpose must not be undone, as the widow’s vow in the mishna. Without the detail the sage might annul such a vow. -/
namespace Talmud.DetailingTheVowBeforeTheSage
open Catalog

def paragraph9 : List String := ["רב", "נחמן", "אמר", "אינו", "צריך", "דאי", "אמרת", "צריך", "זימנין", "דגייז", "ליה", "לדיבוריה", "וחכם", "מאי", "דשמע", "מיפר"]
def paragraph10 : List String := ["רב", "פפא", "אמר", "צריך", "משום", "מילתא", "דאיסורא"]

def words : List String := paragraph9 ++ paragraph10
abbrev partialAnnulment (detailRequired cutsShort : Bool) := detailRequired && cutsShort
abbrev sageRisk (detailed purposeForbidden : Bool) := !detailed && purposeForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 4 = ["זימנין", "דגייז", "ליה", "לדיבוריה"]) ∧
    (partialAnnulment true true = true ∧ partialAnnulment false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 7 = ["רב", "פפא", "אמר", "צריך", "משום", "מילתא", "דאיסורא"]) ∧
    (sageRisk false true = true ∧ sageRisk true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DetailingTheVowBeforeTheSage
