import VerifiedTalmud.Catalog
/-! 31b:3–4. Beast marks the animal class left after excluding birds and meal offerings. Fix altar consecration. Compare the cited positions on offspring within the restricted domain. -/
namespace Talmud.AnimalScopeOfSubstitution
open Catalog

def paragraph3 : List String := ["גמ׳", "וכללא", "הוא", "דכל", "קדשי", "מזבח", "עושין", "תמורה", "והרי", "עופות", "דקדשי", "מזבח", "הן", "ותנן", "המנחות", "והעופות", "אין", "עושין", "תמורה", "כי", "קתני", "אבהמה"]
def paragraph4 : List String := ["והרי", "ולד", "קדשי", "מזבח", "הוא", "ותנן", "אין", "הולד", "עושה", "תמורה", "הא", "מני", "ר'", "יהודה", "היא", "דאמר", "ולד", "עושה", "תמורה"]

def words : List String := paragraph3 ++ paragraph4
abbrev substitutes (beast offspring allowYoung : Bool) := beast && (!offspring || allowYoung)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 8 = ["המנחות", "והעופות", "אין", "עושין", "תמורה", "כי", "קתני", "אבהמה"]) ∧
    (substitutes false o a = false ∧ substitutes true false a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (b o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 4 = ["אין", "הולד", "עושה", "תמורה"] ∧
     (words.drop 35).take 6 = ["יהודה", "היא", "דאמר", "ולד", "עושה", "תמורה"]) ∧
    (substitutes b o true ≠ substitutes b o false ↔ b = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

end Talmud.AnimalScopeOfSubstitution
