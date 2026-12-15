import VerifiedTalmud.Catalog
/-! 52a:23–24. Assume withdrawal before delivery followed by purchase at the current price. Ignore transaction costs. Combine the two favorable branches as the students propose. Sheisha objects to the overall benefit, so the calculation concerns the immediate price alone. -/
namespace Talmud.PriceChangesBeforeOrphansTakeDelivery
open Catalog

def paragraph23 : List String := ["יהבי", "יתמי", "זוזי", "אפירי", "זול", "לא", "יהא", "כח", "הדיוט", "חמור", "מן", "הקדש", "אייקר", "סבור", "מינה", "היינו", "דרב", "חנילאי", "בר", "אידי"]
def paragraph24 : List String := ["אמר", "להו", "רב", "שישא", "בריה", "דרב", "אידי", "הא", "רעה", "היא", "לדידהו"]

def words : List String := paragraph23 ++ paragraph24
abbrev proposedCost (paid current : Nat) := min paid current

def inPassage (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((words.drop 16).take 4 = ["דרב", "חנילאי", "בר", "אידי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 22).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (p c : Nat) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 0).take 12 = ["יהבי", "יתמי", "זוזי", "אפירי", "זול", "לא", "יהא", "כח", "הדיוט", "חמור", "מן", "הקדש"]) ∧
    (c < p → p - proposedCost p c = p - c) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold proposedCost; omega

theorem consequence (p c : Nat) :
    (inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 12).take 8 = ["אייקר", "סבור", "מינה", "היינו", "דרב", "חנילאי", "בר", "אידי"] ∧
     (words.drop 20).take 11 = ["אמר", "להו", "רב", "שישא", "בריה", "דרב", "אידי", "הא", "רעה", "היא", "לדידהו"]) ∧
    (p < c → c - proposedCost p c = c - p) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold proposedCost; omega

end Talmud.PriceChangesBeforeOrphansTakeDelivery
