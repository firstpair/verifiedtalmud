import VerifiedTalmud.Catalog
/-! 66a:1–2. The first flag marks that the leg counts as a shoe, which Rabbi Yose denies; the second marks the public domain. Rabbi Yose is the Tanna of the mishna. The first flag marks a wooden object, the second a receptacle for pads; with a receptacle it is a wooden vessel. -/
namespace Talmud.WoodenLegOnShabbat
open Catalog

def paragraph1 : List String := ["ורבי", "יוסי", "אוסר"]
def paragraph2 : List String := ["ואם", "יש", "לו", "בית", "קיבול", "כתיתין", "טמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev outPermitted (legIsShoe publicDomain : Bool) := legIsShoe || !publicDomain
abbrev susceptible (wooden receptacle : Bool) := wooden && receptacle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "אוסר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["ורבי", "יוסי", "אוסר"]) ∧
    (outPermitted false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 4 = ["בית", "קיבול", "כתיתין", "טמא"]) ∧
    (susceptible true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WoodenLegOnShabbat
