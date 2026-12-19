import VerifiedTalmud.Catalog
/-! 53b:3. Use the alternative interpretation under the Rabbis. With a total loss of four units the ordinary ox is assigned half. Abaye’s forewarned ox pays that whole assigned share. In the first version the innocuous ox pays half of its assigned half. A positive loss measured in quarters makes the distinction strict. -/
namespace Talmud.GoringAndTheHalfShare
open Catalog

def words : List String := ["איבעית", "אימא", "הא", "והא", "כרבנן", "הא", "בתם", "הא", "במועד"]

def context53bp1 : List String := ["שור", "ושור", "פסולי", "המוקדשין", "שנגחו", "(מאי", "ניהו", "שור", "בכור", "דלא", "פריק", "ליה)", "אביי", "אמר", "משלם", "ח\"נ", "רבינא", "אמר", "משלם", "רביע", "נזק"]
def payment (forewarned : Bool) (quarter : Nat) := if forewarned then 2*quarter else quarter
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context53bp1.drop 12).take 2 = ["אביי", "אמר"]) else
  if p = «ravina-(i)» then decide ((context53bp1.drop 16).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (u : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["הא", "והא", "כרבנן"]) ∧
    (payment true u + payment true u = 4*u) := by
  refine ⟨by decide, ?_⟩
  simp [payment]
  omega

theorem consequence (u : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 4 = ["הא", "בתם", "הא", "במועד"]) ∧
    (0 < u → 2 * payment false u = payment true u ∧ payment false u < payment true u) := by
  refine ⟨by decide, ?_⟩
  simp [payment] <;> omega

end Talmud.GoringAndTheHalfShare
