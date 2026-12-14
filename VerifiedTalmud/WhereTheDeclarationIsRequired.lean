import VerifiedTalmud.Catalog
/-! 6a:16–17. The first flag says the people are preoccupied with their market, the second that they live in the same town. Being busy with the market, they do not come to know the others’ signatures. Sages are numbered 1 for Rav Sheshet and 2 for Rava; the flag says the agent stays in the same neighborhood. Rav Sheshet requires the declaration from one neighborhood to another, Rava even within the same neighborhood. Rabba bar Avuh’s requirement, from one side of the street to the other, is between them. -/
namespace Talmud.WhereTheDeclarationIsRequired
open Catalog

def paragraph16 : List String := ["והני", "בדהנך", "לא", "ידעי", "מ\"ט", "בשוקייהו", "טרידי"]
def paragraph17 : List String := ["רבה", "בר", "אבוה", "מצריך", "מערסא", "לערסא", "רב", "ששת", "מצריך", "משכונה", "לשכונה", "ורבא", "מצריך", "באותה", "שכונה"]

def words : List String := paragraph16 ++ paragraph17
abbrev recognizes (busyInMarket sameTown : Bool) : Bool := sameTown && !busyInMarket
abbrev mustDeclare (sage : Nat) (sameNeighborhood : Bool) : Bool := if sage = 2 then true else !sameNeighborhood

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 7).take 4 = ["רבה", "בר", "אבוה", "מצריך"]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 3 = ["רב", "ששת", "מצריך"]) else
  if p = «rava» then decide ((words.drop 18).take 2 = ["ורבא", "מצריך"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["והני", "בדהנך", "לא", "ידעי", "מ\"ט", "בשוקייהו", "טרידי"]) ∧
    (recognizes b s = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 9 = ["רב", "ששת", "מצריך", "משכונה", "לשכונה", "ורבא", "מצריך", "באותה", "שכונה"]) ∧
    (mustDeclare 2 s = true ∧ mustDeclare 1 true = false ∧ mustDeclare 1 false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhereTheDeclarationIsRequired
