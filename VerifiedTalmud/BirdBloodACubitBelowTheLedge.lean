import VerifiedTalmud.Catalog
/-! 97b:6–7. The flags mark blood on the altar wall and that it was a cubit below his feet. The cubit below does not matter: the offering is valid. A cubit of five handbreadths below a ledge three handbreadths above the midline puts the blood two handbreadths below it. -/
namespace Talmud.BirdBloodACubitBelowTheLedge
open Catalog

def paragraph6 : List String := ["אלא", "הא", "דתניא", "גבי", "עולת", "העוף", "היה", "עולה", "בכבש", "ופנה", "לסובב", "ובא", "לו", "לקרן", "דרומית", "[מזרחית]", "ומולק", "את", "ראשה", "ממול", "ערפה", "ומבדיל", "ומוצה", "את", "דמה", "על", "קיר", "המזבח", "ואם", "עשאה", "למטה", "מרגליו", "אפילו", "אמה", "אחת", "כשירה"]
def paragraph7 : List String := ["הא", "קא", "יהיב", "עליונה", "למטה", "משני", "טפחים"]

def words : List String := paragraph6 ++ paragraph7
abbrev birdValid (onWall cubitBelowFeet : Bool) : Bool := onWall || (onWall && cubitBelowFeet)
abbrev belowMidline (cubit ledgeAbove : Nat) : Nat := cubit - ledgeAbove

theorem textualCase (w : Bool) :
    ((words.drop 28).take 8 = ["ואם", "עשאה", "למטה", "מרגליו", "אפילו", "אמה", "אחת", "כשירה"]) ∧
    (birdValid w true = birdValid w false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c l : Nat) :
    ((words.drop 36).take 7 = ["הא", "קא", "יהיב", "עליונה", "למטה", "משני", "טפחים"]) ∧
    (c = 5 → l = 3 → belowMidline c l = 2) := by
  refine ⟨by decide, ?_⟩
  unfold belowMidline
  omega

end Talmud.BirdBloodACubitBelowTheLedge
