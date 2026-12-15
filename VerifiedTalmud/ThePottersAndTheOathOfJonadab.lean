import VerifiedTalmud.Catalog
/-! 91b:11. The gloss introduces the sons, with Jonadab son of Rechab as their father. Treat the description distributively over the sons of Jonadab. -/
namespace Talmud.ThePottersAndTheOathOfJonadab
open Catalog

def words : List String := ["(דברי", "הימים", "א", "ד,", "כג)", "המה", "היוצרים", "ויושבי", "נטעים", "וגדרה", "עם", "המלך", "במלאכתו", "ישבו", "שם", "המה", "היוצרים", "אלו", "בני", "יונדב", "בן", "רכב", "שנצרו", "שבועת", "אביהם"]

abbrev reading := (words.drop 17).take 2
abbrev faithful (sons kept : List Nat) := ∀ child ∈ sons, child ∈ kept

def inPassage (p : Person) : Bool :=
  if p = «jonadab-the-son-of-rechab» then decide ((words.drop 19).take 3 = ["יונדב", "בן", "רכב"]) else
  false

theorem textualCase  :
    (inPassage «jonadab-the-son-of-rechab» = true ∧
     (words.drop 15).take 7 = ["המה", "היוצרים", "אלו", "בני", "יונדב", "בן", "רכב"]) ∧
    (reading = ["אלו","בני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (sons kept : List Nat) (child : Nat) :
    (inPassage «jonadab-the-son-of-rechab» = true ∧
     (words.drop 22).take 3 = ["שנצרו", "שבועת", "אביהם"]) ∧
    (faithful sons kept → child ∈ sons → child ∈ kept) := by
  refine ⟨by decide, ?_⟩
  intro h hc
  exact h child hc

end Talmud.ThePottersAndTheOathOfJonadab
