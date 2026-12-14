import VerifiedTalmud.Catalog
/-! 140b:21–22. The flags mark a hovering mother, wings that touch the nest, and touching from the side. The mishna obliges sending when the wings touch the nest from the side. -/
namespace Talmud.MotherBirdTouchingFromTheSide
open Catalog

def paragraph21 : List String := ["מעופפת", "איצטריך", "ליה", "דאפי'", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח"]
def paragraph22 : List String := ["והאנן", "תנן", "בזמן", "שכנפיה", "נוגעות", "בקן", "חייב", "לשלח", "אמר", "ר'", "ירמיה", "כי", "קתני", "מתניתא", "בנוגע", "מן", "הצד"]

def words : List String := paragraph21 ++ paragraph22
abbrev mustSend (hovering wingsTouch fromSide : Bool) : Bool := !hovering || (wingsTouch && fromSide)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 1 = ["ירמיה"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["מעופפת", "איצטריך", "ליה"]) ∧
    (mustSend true true false = false ∧ mustSend false w s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 6 = ["כי", "קתני", "מתניתא", "בנוגע", "מן", "הצד"]) ∧
    (mustSend true w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MotherBirdTouchingFromTheSide
