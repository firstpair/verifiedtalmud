import VerifiedTalmud.Catalog
/-! 99a:12–13. The entries record contact and service during acute mourning in the initial reconciliation. Even after immersion these permissions differ. Ami reports Yohanan’s distinction. Contact varies while the bar on service remains. Later objections are outside this initial answer. -/
namespace Talmud.ImmersionAndContactDuringAcuteMourning
open Catalog

def paragraph12 : List String := ["אונן", "נוגע", "ואינו", "מקריב", "כו':", "אונן", "נוגע", "ורמינהי", "אונן", "ומחוסר", "כיפורים", "צריכין", "טבילה", "לקודש"]
def paragraph13 : List String := ["א\"ר", "אמי", "א\"ר", "יוחנן", "לא", "קשיא", "כאן", "בשטבל", "כאן", "בשלא", "טבל"]

def words : List String := paragraph12 ++ paragraph13
abbrev mourner118 (immersed : Bool) := (immersed,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 15).take 1 = ["אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אונן", "נוגע", "ואינו", "מקריב"] ∧
     (words.drop 8).take 6 = ["אונן", "ומחוסר", "כיפורים", "צריכין", "טבילה", "לקודש"]) ∧
    ((mourner118 true).1 ≠ (mourner118 true).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["א\"ר", "אמי", "א\"ר", "יוחנן", "לא", "קשיא", "כאן", "בשטבל", "כאן", "בשלא", "טבל"]) ∧
    ((mourner118 i).1 ≠ (mourner118 (!i)).1 ∧ (mourner118 i).2 = (mourner118 (!i)).2) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImmersionAndContactDuringAcuteMourning
