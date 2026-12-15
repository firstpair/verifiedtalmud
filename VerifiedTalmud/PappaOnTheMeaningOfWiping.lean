import VerifiedTalmud.Catalog
/-! 16b:12. The objection takes the verb in the context of personal hygiene. This models the scope of the cited saying. He reads the verb as referring to a wound. The earlier saying therefore addresses a different context. -/
namespace Talmud.PappaOnTheMeaningOfWiping
open Catalog

def words : List String := ["ואין", "מקנחין", "בה", "תיפוק", "ליה", "משום", "דאמר", "מר", "המקנח", "בדבר", "שהאור", "שולטת", "בו", "שיניו", "נושרות", "אמר", "רב", "פפא", "קינוח", "פי", "מכה", "קאמרינן:"]

inductive Context where | personal | wound deriving DecidableEq
abbrev reading (pappa : Bool) := if pappa then Context.wound else Context.personal
abbrev earlierRule (c : Context) := c = .personal

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["ואין", "מקנחין", "בה", "תיפוק", "ליה"]) ∧
    (earlierRule (reading false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 7 = ["אמר", "רב", "פפא", "קינוח", "פי", "מכה", "קאמרינן:"]) ∧
    (reading true = .wound ∧ ¬ earlierRule (reading true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaOnTheMeaningOfWiping
