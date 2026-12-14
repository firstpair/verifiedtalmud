import VerifiedTalmud.Catalog
/-! 131a:12–13. The flags record whether the recipient is a legal heir and whether the inheritance to one party is paired, in the same document, with a gift to another. Paired, even the Rabbis concede that both take effect. The paragraph gives two attributions for the speaker, Rav Naḥumi or Rav Ḥananya bar Minyumi, so neither speaker is linked. Both versions agree that the objection was put to Abaye. -/
namespace Talmud.GiftBesideInheritance
open Catalog

def paragraph12 : List String := ["והוה", "לזה", "במתנה", "ולזה", "בירושה", "וכל", "לזה", "בירושה", "ולזה", "במתנה", "אפי'", "רבנן", "מודו"]
def paragraph13 : List String := ["אמר", "ליה", "רב", "נחומי", "ואית", "דאמר", "רב", "חנניה", "בר", "מניומי", "לאביי"]

def words : List String := paragraph12 ++ paragraph13
abbrev rabbisUphold (toHeir paired : Bool) := toHeir || paired
abbrev objectionHeardBy (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["לאביי"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["לזה", "בירושה", "ולזה", "במתנה"]) ∧
    (rabbisUphold h p = true ↔ (h = true ∨ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["ואית", "דאמר", "רב", "חנניה", "בר", "מניומי", "לאביי"]) ∧
    (objectionHeardBy «abaye» = true ∧ ∀ p : Person, objectionHeardBy p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.GiftBesideInheritance
