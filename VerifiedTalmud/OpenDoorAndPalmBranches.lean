import VerifiedTalmud.Catalog
/-! 10a:8. The flags mark a man never married before and his claim to have found an open orifice. The flags mark the inexperience and the claim. A man never married who knows an open orifice reveals his own promiscuity, so he is flogged with palm branches. -/
namespace Talmud.OpenDoorAndPalmBranches
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרב", "נחמן", "אמר", "ליה", "פתח", "פתוח", "מצאתי", "אמר", "ליה", "רב", "נחמן", "אסבוהו", "כופרי", "מברכתא", "חביטא", "ליה"]

abbrev claimsOpen (neverMarried foundOpen : Bool) := neverMarried && foundOpen
abbrev flogged (neverMarried claim : Bool) := neverMarried && claim

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 3 = ["פתח", "פתוח", "מצאתי"]) ∧
    (claimsOpen true true = true ∧ claimsOpen m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 2 = ["אסבוהו", "כופרי"]) ∧
    (flogged true true = true ∧ flogged false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OpenDoorAndPalmBranches
