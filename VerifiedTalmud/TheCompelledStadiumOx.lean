import VerifiedTalmud.Catalog
/-! 41a:4. The report in support of Rav treats this stadium ox as compelled. The first finding concerns liability in this example alone. The passage affirms fitness for the altar while denying liability in the same case. -/
namespace Talmud.TheCompelledStadiumOx
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "שור", "האיצטדין", "אינו", "חייב", "מיתה", "וכשר", "לגבי", "מזבח", "מפני", "שהוא", "כמעושה:"]

inductive Finding where | deathLiability | altarFitness deriving DecidableEq
abbrev verdict : Finding → Bool | .deathLiability => false | .altarFitness => true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["תניא", "כוותיה", "דרב", "שור", "האיצטדין", "אינו", "חייב", "מיתה"]) ∧
    (verdict .deathLiability = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["וכשר", "לגבי", "מזבח", "מפני", "שהוא", "כמעושה:"]) ∧
    ([Finding.deathLiability,.altarFitness].filter verdict = [.altarFitness]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCompelledStadiumOx
