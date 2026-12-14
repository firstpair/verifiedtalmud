import VerifiedTalmud.Catalog
/-! 42b:3–4. Both the major loss (the fall in his value) and the minor loss (his daily wage). Only the daily loss; so the case of the ox, which pays damage alone, is harder on his view. -/
namespace Talmud.HalfSlaveInjuryPayment
open Catalog

def paragraph3 : List String := ["הניחא", "לאביי", "דאמר", "נותן", "לו", "שבת", "גדולה", "ושבת", "קטנה", "שפיר"]
def paragraph4 : List String := ["אלא", "לרבא", "דאמר", "אינו", "נותן", "לו", "אלא", "שבתו", "שבכל", "יום", "ויום", "האי", "שור", "הוא", "ושור", "אינו", "משלם", "אלא", "נזק"]

def words : List String := paragraph3 ++ paragraph4
abbrev payment (abayeView : Bool) (major daily : Nat) : Nat := cond abayeView (major + daily) daily

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["הניחא", "לאביי", "דאמר"]) else
  if p = «rava» then decide ((words.drop 10).take 3 = ["אלא", "לרבא", "דאמר"]) else
  false

theorem textualCase (m d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["נותן", "לו", "שבת", "גדולה", "ושבת", "קטנה"]) ∧
    (payment true m d = m + d) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (m d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["אינו", "נותן", "לו", "אלא", "שבתו", "שבכל", "יום", "ויום"]) ∧
    (payment false m d = d) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.HalfSlaveInjuryPayment
