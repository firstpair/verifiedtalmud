import VerifiedTalmud.Catalog
/-! 50b:17–18. A true flag selects the first attribution. The text records both. A true flag means some of the leaves are exposed. Rav Mordekhai brings the objection to Rava. -/
namespace Talmud.ReedScraperAttribution
open Catalog

def paragraph17 : List String := ["מר", "זוטרא", "ואיתימא", "רב", "אשי", "אמר", "בגורדיתא", "דקני", "שפיר", "דמי"]
def paragraph18 : List String := ["אמר.", "ליה", "רב", "מרדכי", "לרבא", "מתיב", "רב", "קטינא", "תיובתא", "הטומן", "לפת", "וצנונות", "תחת", "הגפן", "אם", "היה", "מקצת", "עליו", "מגולים", "אינו", "חושש"]

def words : List String := paragraph17 ++ paragraph18
abbrev speaker (first : Bool) : Person := if first then «mar-zutra» else «rav-ashi»
abbrev concern (exposed : Bool) := !exposed

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 13).take 1 = ["מרדכי"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["לרבא"]) else
  if p = «rav-ketina» then decide ((words.drop 17).take 1 = ["קטינא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 0).take 6 = ["מר", "זוטרא", "ואיתימא", "רב", "אשי", "אמר"]) ∧
    (speaker true = «mar-zutra» ∧ speaker false = «rav-ashi» ∧ speaker true ≠ speaker false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 24).take 7 = ["אם", "היה", "מקצת", "עליו", "מגולים", "אינו", "חושש"]) ∧
    (concern e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ReedScraperAttribution
