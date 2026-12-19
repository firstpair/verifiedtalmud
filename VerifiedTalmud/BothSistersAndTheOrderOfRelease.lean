import VerifiedTalmud.Catalog
/-! 27b:10. For Rabbi Yosei bar Ḥanina’s challenge to Rabbi Yoḥanan, take “these” to select the actual two sisters. A generic plural loses that specificity even if both actions are possible elsewhere. The continuation treats release as the prescribed course for both and rules out levirate marriage outright. A mere report of what happened, or a view allowing marriage after a different order, fails one of these demands. -/
namespace Talmud.BothSistersAndTheOrderOfRelease
open Catalog

def words : List String := ["ולימא", "ליה", "מאי", "חולצות", "חולצות", "דעלמא", "הרי", "אלו", "קתני", "ולימא", "דחליץ", "ליה", "לראשונה", "ברישא", "חולצות"]

def context27bp8 : List String := ["איתיביה", "ר'", "יוסי", "בר", "חנינא", "לרבי", "יוחנן", "ארבעה", "אחין", "ב'", "מהם", "נשואים", "ב'", "אחיות", "ומתו", "הנשואין", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ואמאי", "ליקו", "חד", "מינייהו", "לחלוץ", "לה", "לשנייה", "ותיהוי", "ראשונה", "לגבי", "אידך", "כיבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה", "תחזור", "להיתירה", "הראשון"]
def context28ap1 : List String := ["לכתחלה", "קתני", "ולימא", "ליה", "גזירה", "דלמא", "קדים", "וחליץ", "לראשונה", "ברישא", "ולא", "מתייבמות", "קתני", "דליכא", "דין", "יבום", "הכא", "כלל"]
def fits (these both planned noMarriage : Bool) :=
  these && both && planned && noMarriage
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context27bp8.drop 1).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context27bp8.drop 5).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (b p n : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["מאי", "חולצות", "חולצות", "דעלמא", "הרי", "אלו", "קתני"]) ∧
    (((context27bp8.drop 18).take 5 = ["הרי", "אלו", "חולצות", "ולא", "מתייבמות"]) ∧ (fits false b p n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases n <;> decide

theorem consequence (p n : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["דחליץ", "ליה", "לראשונה", "ברישא", "חולצות"]) ∧
    (((context27bp8.drop 18).take 5 = ["הרי", "אלו", "חולצות", "ולא", "מתייבמות"] ∧ (context28ap1.drop 0).take 2 = ["לכתחלה", "קתני"] ∧ (context28ap1.drop 10).take 8 = ["ולא", "מתייבמות", "קתני", "דליכא", "דין", "יבום", "הכא", "כלל"]) ∧ (fits true true p n = true ↔ p = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

end Talmud.BothSistersAndTheOrderOfRelease
