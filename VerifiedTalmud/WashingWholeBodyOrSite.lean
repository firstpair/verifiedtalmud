import VerifiedTalmud.Catalog
/-! 134b:12–13. The flags mark washing the whole body and washing the site of circumcision alone. The Tanna whose view Rabbi Elazar adopts is named by an abbreviation. The report came with Rav Dimi. The larger washing includes the smaller. -/
namespace Talmud.WashingWholeBodyOrSite
open Catalog

def paragraph12 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "אלעזר", "הלכה", "כר\"א", "בן", "עזריה"]
def paragraph13 : List String := ["הוו", "בה", "במערבא", "הרחצת", "כל", "גופו", "או", "הרחצת", "מילה"]

def words : List String := paragraph12 ++ paragraph13
abbrev covered (wholeBody : Bool) (siteOnly : Bool) := wholeBody || siteOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 6 = ["הרחצת", "כל", "גופו", "או", "הרחצת", "מילה"]) ∧
    (covered w s = false ↔ w = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) ∧
    (covered true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WashingWholeBodyOrSite
