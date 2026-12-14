import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:10–11. The first flag marks a hire as against a price, the second a harlot as against a dog. The verse names the hire of a harlot and the price of a dog. Of the four combinations the verse forbids two. -/
namespace Talmud.TwoNotFour
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "רבא", "מפרזקיא", "לרב", "אשי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "אין", "זנות", "בבהמה", "דכתיב", "(דברים", "כג,", "יט)", "לא", "תביא", "אתנן", "זונה", "ומחיר", "כלב", "וגו'"]
def paragraph11 : List String := ["ותניא", "אתנן", "כלב", "ומחיר", "זונה", "מותרין", "שנאמר", "גם", "שניהם", "שנים", "ולא", "ארבעה"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenForAltar (hire harlot : Bool) := hire == harlot

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzika» then decide ((words.drop 2).take 2 = ["רבא", "מפרזקיא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (h z : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 3 = ["אין", "זנות", "בבהמה"]) ∧
    (forbiddenForAltar h z = true ↔ h = z) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases z <;> decide

theorem consequence (all forbidden : Nat) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 3 = ["שנים", "ולא", "ארבעה"]) ∧
    (all = 4 → forbidden = 2 → all - forbidden = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoNotFour
