import VerifiedTalmud.Catalog
/-! 88a:10–11. Treat being set in order for forgiveness as a prerequisite of completed forgiveness. Under that assumption the two descriptions can differ only if preparation has occurred but completion has not. This is a distinction between readings of the wording. In the prerequisite model preparation alone leaves two possible completion states. The further assurance in the year-long report is an additional claim, not a logical consequence of the prerequisite. -/
namespace Talmud.NahmanAndTheTwoStagesOfForgiveness
open Catalog

def paragraph10 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "הרואה", "קרי", "ביוה\"כ", "עונותיו", "מחולין", "לו", "והתניא", "עונותיו", "סדורין", "מאי", "סדורין", "סדורין", "לימחל"]
def paragraph11 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "הרואה", "קרי", "ביוה\"כ", "ידאג", "כל", "השנה", "כולה", "ואם", "עלתה", "לו", "שנה", "מובטח", "לו", "שהוא", "בן", "העולם", "הבא", "אמר", "רב", "נחמן", "בר", "יצחק", "תדע", "שכל", "העולם", "כולו", "רעב", "והוא", "שבע", "כי", "אתא", "רב", "דימי", "אמר", "מפיש", "חיי", "סגי", "ומסגי"]

def words : List String := paragraph10 ++ paragraph11
def compatible (pending forgiven : Bool) := !forgiven || pending

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 40).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["עונותיו", "מחולין", "לו"] ∧
     (words.drop 12).take 2 = ["עונותיו", "סדורין"] ∧
     (words.drop 16).take 2 = ["סדורין", "לימחל"]) ∧
    ((compatible p f = true ∧ p ≠ f) ↔ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 4 = ["ידאג", "כל", "השנה", "כולה"] ∧
     (words.drop 29).take 6 = ["ואם", "עלתה", "לו", "שנה", "מובטח", "לו"] ∧
     (words.drop 16).take 2 = ["סדורין", "לימחל"]) ∧
    (¬ ∃ g : Bool → Bool, ∀ p f, compatible p f = true → g p = f) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨g,h⟩; have e := (h true true rfl).symm.trans (h true false rfl); contradiction

end Talmud.NahmanAndTheTwoStagesOfForgiveness
