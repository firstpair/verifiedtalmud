import VerifiedTalmud.Catalog
/-! 37a:7–8. Scripture mentions Levi both below and above the mountain, so the tribe was split: two placements. Rabbi Eliezer ben Ya’akov is left unnamed because the catalog has two identical entries for him. The first flag marks Rabbi Yoshiya’s view, the second a Levite fit for service, the third an elder of priesthood or Levites. Rabbi Yoshiya puts the fit ones below; the first view puts the elders below. -/
namespace Talmud.LeviBelowAndAbove
open Catalog

def paragraph7 : List String := ["תניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "אי", "אפשר", "לומר", "לוי", "למטה", "שכבר", "נאמר", "למעלה", "ואי", "אפשר", "לומר", "למעלה", "שכבר", "נאמר", "למטה"]
def paragraph8 : List String := ["הא", "כיצד", "זקני", "כהונה", "ולויה", "למטה", "והשאר", "למעלה", "רבי", "יאשיה", "אומר", "כל", "הראוי", "לשרת", "למטה", "והשאר", "למעלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev placements (below above : Bool) : Nat := (if below then 1 else 0) + (if above then 1 else 0)
abbrev standsBelow (yoshiya fitToServe elder : Bool) : Bool := if yoshiya then fitToServe else elder

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 29).take 2 = ["רבי", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 6).take 8 = ["אי", "אפשר", "לומר", "לוי", "למטה", "שכבר", "נאמר", "למעלה"]) ∧
    (placements true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e f : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 32).take 6 = ["כל", "הראוי", "לשרת", "למטה", "והשאר", "למעלה"]) ∧
    (standsBelow true true e = true ∧ standsBelow false f true = true ∧ standsBelow true false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.LeviBelowAndAbove
