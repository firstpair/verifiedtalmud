import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74a:23. Rava bar Rav Yitzḥak (catalog spelling רבא בר יצחק; the English reads Rava bar Yitzḥak) reports it from Rav: two named transmitters and the Gemara that cites them make three links. The first flag marks that the question was asked, the second that a named Amora answers it. Here both hold: the answer comes from Rav through Rava bar Rav Yitzḥak. -/
namespace Talmud.RavaBarYitzhakOnTheMinorMitzva
open Catalog

def words : List String := ["מאי", "מצוה", "קלה", "אמר", "רבא", "בר", "רב", "יצחק", "אמר", "רב"]

abbrev links (transmitters : Nat) : Nat := transmitters + 1
abbrev answered (asked named : Bool) : Bool := asked && named

def inPassage (p : Person) : Bool :=
  if p = «rava-b-yitzhak» then decide ((words.drop 4).take 4 = ["רבא", "בר", "רב", "יצחק"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 7 = ["אמר", "רבא", "בר", "רב", "יצחק", "אמר", "רב"]) ∧
    (t = 2 → links t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold links
  omega

theorem consequence (a n : Bool) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["מאי", "מצוה", "קלה"]) ∧
    (answered a n = true ↔ a = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.RavaBarYitzhakOnTheMinorMitzva
