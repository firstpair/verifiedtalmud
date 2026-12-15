import VerifiedTalmud.Catalog
/-! 26b:9. Rav Pappa says the words “and of one who is not a man” exclude an animal, since licentiousness does not apply to an animal; the flags mark a human partner and an animal partner of the warning. Rav Pappa, the Amora; anyone the model marks as giving this explanation is he. -/
namespace Talmud.RavPappaExcludesAnAnimal
open Catalog

def words : List String := ["ואלא", "למעוטי", "מאי", "א\"ר", "פפא", "למעוטי", "בהמה", "דאין", "זנות", "בבהמה"]

abbrev sotaWarning (manPartner animalPartner : Bool) : Bool := manPartner && !animalPartner
abbrev excluder (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 1 = ["פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 3 = ["דאין", "זנות", "בבהמה"]) ∧
    (sotaWarning true false = true ∧ sotaWarning m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 3 = ["פפא", "למעוטי", "בהמה"]) ∧
    (∀ p : Person, excluder p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavPappaExcludesAnAnimal
