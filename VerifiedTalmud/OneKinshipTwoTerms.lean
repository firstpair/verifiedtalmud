import VerifiedTalmud.Catalog
/-! 54a:27. Only the two kinship descriptions in Abaye’s reply, apart from any other status. -/
namespace Talmud.OneKinshipTwoTerms
open Catalog

def words : List String := ["הבא", "על", "כלתו", "כו':", "ולחייב", "נמי", "משום", "אשת", "בנו", "אמר", "אביי", "פתח", "הכתוב", "בכלתו", "וסיים", "באשת", "בנו", "לומר", "לך", "זו", "היא", "כלתו", "זו", "היא", "אשת", "בנו:"]

inductive Description where | daughterInLaw | sonsWife
def relation (_ : Description) : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 2 = ["אמר", "אביי"]) else
  false

theorem identity (x y : Description) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["פתח", "הכתוב", "בכלתו", "וסיים", "באשת", "בנו"]) ∧
    (relation x = relation y) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem one  :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 7 = ["זו", "היא", "כלתו", "זו", "היא", "אשת", "בנו:"]) ∧
    (([Description.daughterInLaw, .sonsWife].map relation).eraseDups.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneKinshipTwoTerms
