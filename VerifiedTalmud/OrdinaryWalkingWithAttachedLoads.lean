import VerifiedTalmud.Catalog
/-! 17b:16. Fix ordinary walking in the injured party’s yard. Sum disjoint losses at full value and group the listed fittings as tack. Compare otherwise identical losses in whole monetary units. -/
namespace Talmud.OrdinaryWalkingWithAttachedLoads
open Catalog

def words : List String := ["תניא", "כותיה", "דרבא", "בהמה", "מועדת", "לשבר", "בדרך", "הלוכה", "כיצד", "בהמה", "שנכנסה", "לחצר", "הניזק", "והזיקה", "בגופה", "דרך", "הלוכה", "ובשערה", "דרך", "הלוכה", "באוכף", "שעליה", "ובשליף", "שעליה", "ובפרומביא", "שבפיה", "ובזוג", "שבצוארה", "וחמור", "במשאו", "ועגלה", "מושכת", "בקרון", "משלם", "נזק", "שלם"]

abbrev compensation (body hair tack load cart : Nat) := (body + hair) + (tack + load + cart)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (b n h t l c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["תניא", "כותיה", "דרבא"] ∧
     (words.drop 10).take 10 = ["שנכנסה", "לחצר", "הניזק", "והזיקה", "בגופה", "דרך", "הלוכה", "ובשערה", "דרך", "הלוכה"] ∧
     (words.drop 20).take 8 = ["באוכף", "שעליה", "ובשליף", "שעליה", "ובפרומביא", "שבפיה", "ובזוג", "שבצוארה"] ∧
     (words.drop 28).take 8 = ["וחמור", "במשאו", "ועגלה", "מושכת", "בקרון", "משלם", "נזק", "שלם"]) ∧
    (compensation (b+n) h t l c = compensation b h t (l+n) c) := by
  refine ⟨by decide, ?_⟩
  unfold compensation; omega

theorem consequence (b h t l c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 8 = ["וחמור", "במשאו", "ועגלה", "מושכת", "בקרון", "משלם", "נזק", "שלם"]) ∧
    (compensation b h t l c = compensation b h t 0 0 ↔ l = 0 ∧ c = 0) := by
  refine ⟨by decide, ?_⟩
  unfold compensation; omega

end Talmud.OrdinaryWalkingWithAttachedLoads
