import VerifiedTalmud.Catalog
/-! 23a:6. In an area of dovecotes, a prior claim by another owner might already settle the question. The first answer makes the dovecotes his own. The passage adds gentile ownership and no owner. The list records the three distinct historical answers to the objection. -/
namespace Talmud.ThreeAnswersForRavasDovecotes
open Catalog

def words : List String := ["רבא", "אמר", "בישוב", "שובכין", "ותיפוק", "ליה", "משום", "שובכין", "גופייהו", "איבעית", "אימא", "דידיה", "ואיבעית", "אימא", "דכנעני", "ואיבעית", "אימא", "דהפקר:"]

abbrev alternatives := ["his own","gentile owned","ownerless"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["רבא", "אמר", "בישוב", "שובכין"] ∧
     (words.drop 4).take 5 = ["ותיפוק", "ליה", "משום", "שובכין", "גופייהו"]) ∧
    (alternatives.head? = some "his own") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 9 = ["איבעית", "אימא", "דידיה", "ואיבעית", "אימא", "דכנעני", "ואיבעית", "אימא", "דהפקר:"]) ∧
    (alternatives.Nodup ∧ alternatives.length = 3 ∧ alternatives.drop 1 = ["gentile owned","ownerless"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAnswersForRavasDovecotes
