import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoReferents
/-! 119a:11–12. The opposing readings of Rav Huna and Rav Ḥisda remain unassigned as in 119a:9. True in the result means the original victim. Reading owner as the present holder instead points to the robber. The second reply distinguishes the victim’s loss as cause from the robber’s loss as recompense. Thus the verse can still be cited while defending the victim reading. Either assignment of the two answers remains possible. -/
namespace Talmud.TheCurrentOwnerAndTheReasonForRequital
open Catalog

def paragraph11 : List String := ["ואידך", "נמי", "הכתיב", "נפש", "בעליו", "יקח", "מאי", "בעליו", "בעליו", "דהשתא"]
def paragraph12 : List String := ["ואידך", "נמי", "הכתיב", "וקבע", "את", "קובעיהם", "נפש", "מה", "טעם", "קאמר", "מה", "טעם", "וקבע", "את", "קובעיהם", "משום", "דקבעי", "נפש"]

def words : List String := paragraph11 ++ paragraph12
abbrev owner1507 (current : Bool) := !current
abbrev reply1507 (explainCause : Bool) := (owner1507 true, if explainCause then some (owner1507 false) else none)
def inPassage (p : Person) : Bool := [«rav-huna»,«rav-chisda»].contains p

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 7 = ["נפש", "בעליו", "יקח", "מאי", "בעליו", "בעליו", "דהשתא"]) ∧
    (owner1507 c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["וקבע", "את", "קובעיהם", "נפש", "מה", "טעם", "קאמר"] ∧
     (words.drop 25).take 3 = ["משום", "דקבעי", "נפש"]) ∧
    ((reply1507 true).1 = (reply1507 false).1 ∧ (reply1507 true).2 = some true ∧ (reply1507 false).2 = none ∧ Talmud.TwoReferents.report «rav-huna» «rav-chisda» True False ∧ Talmud.TwoReferents.report «rav-huna» «rav-chisda» False True) := by
  refine ⟨by decide, ?_⟩
  simp [owner1507,Talmud.TwoReferents.report]

end Talmud.TheCurrentOwnerAndTheReasonForRequital
