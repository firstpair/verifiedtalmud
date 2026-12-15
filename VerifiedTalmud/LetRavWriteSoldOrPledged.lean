import VerifiedTalmud.Catalog
/-! 69a:2. If Rav meant property that was sold, let him write “sold”: wording 1. If he meant property that was pledged, let him write “pledged”: wording 2; his ambiguous term shows he meant something else. -/
namespace Talmud.LetRavWriteSoldOrPledged
open Catalog

def words : List String := ["ורב", "אי", "מכרו", "קמיבעיא", "ליה", "נכתוב", "ליה", "מכרו", "אי", "משכנו", "קא", "מיבעיא", "ליה", "נכתוב", "ליה", "משכנו"]

abbrev wording (sold pledged : Bool) : Nat := if sold then 1 else if pledged then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["ורב", "אי", "מכרו", "קמיבעיא", "ליה"]) ∧
    (wording true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["אי", "משכנו", "קא", "מיבעיא", "ליה"]) ∧
    (wording false true = 2 ∧ wording false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetRavWriteSoldOrPledged
