import VerifiedTalmud.Catalog
/-! 7a:10. Pappa distinguishes being distanced from being excommunicated. True records a prohibition on receiving benefit. The closing question leaves the disputed formulation unspecified in this paragraph. None distinguishes that open question from an agreed permission. -/
namespace Talmud.PappasTwoAgreedFormulas
open Catalog

def words : List String := ["אמר", "רב", "פפא", "בנדינא", "מינך", "דכולי", "עלמא", "לא", "פליגי", "דאסור", "משמתנא", "מינך", "לכולי", "עלמא", "שרי", "במאי", "פליגי"]

inductive Formula where | distanced | excommunicated | disputed deriving DecidableEq
abbrev forbidden : Formula → Option Bool | .distanced => some true | .excommunicated => some false | .disputed => none

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 7 = ["בנדינא", "מינך", "דכולי", "עלמא", "לא", "פליגי", "דאסור"] ∧
     (words.drop 10).take 5 = ["משמתנא", "מינך", "לכולי", "עלמא", "שרי"]) ∧
    (forbidden .distanced = some true ∧ forbidden .excommunicated = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 2 = ["במאי", "פליגי"]) ∧
    (forbidden .disputed ≠ forbidden .distanced ∧ forbidden .disputed ≠ forbidden .excommunicated) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasTwoAgreedFormulas
