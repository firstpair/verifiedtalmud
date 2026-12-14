import VerifiedTalmud.Catalog
/-! 40b:7–8. The giver eats it; the first flag marks that the denying recipient himself is alive. Rav Ḥisda speaks of the recipient himself, Rabba of his son, where the produce is deposited with a third party; with the son (first flag false) the giver does not eat it. -/
namespace Talmud.ProduceOfTheDisclaimedField
open Catalog

def paragraph7 : List String := ["מי", "אוכל", "פירות", "רב", "חסדא", "אמר", "נותן", "אוכל", "פירות", "ורבה", "אמר", "משלשין", "את", "הפירות"]
def paragraph8 : List String := ["ולא", "פליגי", "הא", "באבא", "הא", "בברא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev giverEats (recipientAlive : Bool) (hisdaCase : Bool) := recipientAlive

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 4 = ["רב", "חסדא", "אמר", "נותן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 2 = ["ורבה", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 3 = ["נותן", "אוכל", "פירות"]) ∧
    (giverEats true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 5 = ["ולא", "פליגי", "הא", "באבא", "הא"]) ∧
    (giverEats false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ProduceOfTheDisclaimedField
