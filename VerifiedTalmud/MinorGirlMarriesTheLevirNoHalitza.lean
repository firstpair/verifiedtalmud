import VerifiedTalmud.Catalog
/-! 61b:6. A boy may be found a eunuch and a girl sexually underdeveloped, so they would encounter a forbidden relative. The speaker, Rabbi Meir, is named only in the English (Hebrew [א"ל]). The flags mark a minor and the risk of proving sterile. She enters levirate marriage but does not perform ḥalitza. The first flag marks a girl minor, the second ḥalitza. -/
namespace Talmud.MinorGirlMarriesTheLevirNoHalitza
open Catalog

def words : List String := ["[א\"ל]", "קטן", "שמא", "ימצא", "סריס", "קטנה", "שמא", "תמצא", "אילונית", "ונמצאו", "פוגעין", "בערוה", "ותניא", "קטנה", "מתייבמת", "ואינה", "חולצת", "דברי", "רבי", "אליעזר"]

abbrev eliezerAllows (minorGirl halitza : Bool) : Bool := !(minorGirl && halitza)
abbrev meirAllows (minor mayProveSterile : Bool) : Bool := !(minor && mayProveSterile)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 3 = ["דברי", "רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 4 = ["קטן", "שמא", "ימצא", "סריס"]) ∧
    (meirAllows true true = false ∧ meirAllows false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 4 = ["קטנה", "מתייבמת", "ואינה", "חולצת"]) ∧
    (eliezerAllows true true = false ∧ eliezerAllows true false = true ∧ eliezerAllows false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MinorGirlMarriesTheLevirNoHalitza
