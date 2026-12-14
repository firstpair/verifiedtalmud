import VerifiedTalmud.Catalog
/-! 62a:2–4. The flags say whether the priest upholds part of the prohibition and whether he voids part of it. Rava speaks of one who says idol worship is entirely permitted, upholding nothing, which is not a lapse of a matter. The flags are as before. A lapse of a matter upholds part of the law and voids part of it. -/
namespace Talmud.HighPriestWhoSaysItIsPermitted
open Catalog

def paragraph2 : List String := ["ורבא", "אמר", "לך", "לא", "באומר", "מותר"]
def paragraph3 : List String := ["אומר", "מותר", "היינו", "העלם", "דבר"]
def paragraph4 : List String := ["באומר", "מותר", "לגמרי", "העלם", "דבר", "קיום", "מקצת", "וביטול", "מקצת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev lapse (upholdsPart voidsPart : Bool) := upholdsPart && voidsPart

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ורבא", "אמר", "לך"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ורבא", "אמר", "לך", "לא", "באומר", "מותר"]) ∧
    (lapse false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (u v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 4 = ["קיום", "מקצת", "וביטול", "מקצת"]) ∧
    (lapse u v = true ↔ u = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases v <;> decide

end Talmud.HighPriestWhoSaysItIsPermitted
