import VerifiedTalmud.Catalog
/-! 46b:4–5. He pays half the damage for the cow and a quarter for the offspring, since it is unknown whether she gave birth before or after the goring. For damages of 4 and 4 that is 2 + 1 = 3. The flags mark that a party claims from another and that he is in possession. The verse “whoever has a matter, let him approach them” puts the proof on the claimant who is not in possession. -/
namespace Talmud.SumkhosHalfAndQuarter
open Catalog

def paragraph4 : List String := ["תניא", "נמי", "הכי", "שור", "שנגח", "את", "הפרה", "ונמצא", "עוברה", "בצדה", "ואינו", "יודע", "אם", "עד", "שלא", "נגחה", "ילדה", "אם", "משנגחה", "ילדה", "משלם", "חצי", "נזק", "לפרה", "ורביע", "נזק", "לולד", "דברי", "סומכוס", "וחכמים", "אומרים", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph5 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "מניין", "להמוציא", "מחבירו", "עליו", "הראיה", "שנאמר", "(שמות", "כד,", "יד)", "מי", "בעל", "דברים", "יגש", "אליהם", "יגיש", "ראיה", "אליהם"]

def words : List String := paragraph4 ++ paragraph5
abbrev sumkhosPayment (cowDamage calfDamage : Nat) : Nat := cowDamage / 2 + calfDamage / 4
abbrev mustProve (claimant possessor : Bool) : Bool := claimant && !possessor

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 28).take 1 = ["סומכוס"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 36).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (c o : Nat) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 20).take 7 = ["משלם", "חצי", "נזק", "לפרה", "ורביע", "נזק", "לולד"]) ∧
    (c = 4 → o = 4 → sumkhosPayment c o = 3) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

theorem consequence (c p : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 39).take 5 = ["מניין", "להמוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (mustProve c p = true ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.SumkhosHalfAndQuarter
