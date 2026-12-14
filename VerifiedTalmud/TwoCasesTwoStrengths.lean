import VerifiedTalmud.Catalog
/-! 13a:8–9. The first flag selects Rabban Gamliel’s view and the second records whether a migo argument is available. Because it changes neither view, each case is needed to show one side’s strength. This is the first case, taught to show the strength of Rabbi Yehoshua’s position. -/
namespace Talmud.TwoCasesTwoStrengths
open Catalog

def paragraph8 : List String := ["וחדא", "לאפוקי", "מדרב", "חייא", "בר", "אבין", "א\"ר", "ששת", "אלא", "לר'", "יוחנן", "תרתי", "למה", "לי"]
def paragraph9 : List String := ["חדא", "להודיעך", "כחו", "דרבן", "גמליאל", "וחדא", "להודיעך", "כחו", "דרבי", "יהושע", "קמייתא", "להודיעך", "כחו", "דרבי", "יהושע", "דאף", "על", "גב", "דאיכא", "למימר", "מיגו", "לא", "מהימנא", "בתרייתא", "להודיעך", "כחו", "דרבן", "גמליאל", "דאע\"ג", "דליכא", "למימר", "מיגו", "מהימנא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev believed (gamliel _migo : Bool) := gamliel

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-sheshet» then decide ((words.drop 7).take 1 = ["ששת"]) else
  if p = «rabban-gamliel» then decide ((words.drop 18).take 1 = ["גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 1 = ["יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["וחדא", "לאפוקי", "מדרב", "חייא", "בר", "אבין"] ∧
     (words.drop 11).take 3 = ["תרתי", "למה", "לי"]) ∧
    (believed g true = believed g false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 8 = ["דאף", "על", "גב", "דאיכא", "למימר", "מיגו", "לא", "מהימנא"]) ∧
    (believed false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoCasesTwoStrengths
