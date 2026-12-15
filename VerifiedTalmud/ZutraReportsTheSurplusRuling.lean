import VerifiedTalmud.Catalog
/-! 91a:8. One wife dies before the husband and the other after him. The first coordinate records the sons’ entitlement. The second contract can count as surplus for the other. Unaddressed sequences are left unspecified. -/
namespace Talmud.ZutraReportsTheSurplusRuling
open Catalog

def words : List String := ["אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "הלכתא", "אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין", "וכתובה", "נעשית", "מותר", "לחברתה"]

abbrev report := («mar-zutra»,«rav-pappa»)
abbrev ruling (firstBefore secondAfter : Bool) := if firstBefore && secondAfter then some (true,true) else none

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא"] ∧
     (words.drop 7).take 9 = ["אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין"]) ∧
    (report.1 = «mar-zutra» ∧ report.2 = «rav-pappa» ∧ (ruling true true).map Prod.fst = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b a : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 4 = ["וכתובה", "נעשית", "מותר", "לחברתה"]) ∧
    (ruling b a = some (true,true) ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.ZutraReportsTheSurplusRuling
