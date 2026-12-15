import VerifiedTalmud.Catalog
/-! 3b:4–5. The number counts the extra cases Rav and Rav Asi add. With any of them the cases exceed the mishna’s fifteen. Rav Asi is Rav’s colleague Rav Assi (I). The flags mark that the case exempts a rival wife and that it extends to the rival of a rival. The mishna lists only cases that reach the rival of a rival. -/
namespace Talmud.FifteenWomenForRavAndRavAsi
open Catalog

def paragraph4 : List String := ["לרב", "ולרב", "אסי", "ליתנינהו"]
def paragraph5 : List String := ["לפי", "שאינה", "בצרת", "צרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev totalCases (extra : Nat) : Nat := 15 + extra
abbrev taughtInMishna (forbidsRival rivalOfRival : Bool) : Bool := forbidsRival && rivalOfRival

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["לרב"]) else
  if p = «rav-assi» then decide ((words.drop 1).take 2 = ["ולרב", "אסי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 4 = ["לרב", "ולרב", "אסי", "ליתנינהו"]) ∧
    (n > 0 → totalCases n > 15) := by
  refine ⟨by decide, ?_⟩
  unfold totalCases
  omega

theorem consequence (r c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 4).take 4 = ["לפי", "שאינה", "בצרת", "צרה"]) ∧
    (taughtInMishna r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.FifteenWomenForRavAndRavAsi
