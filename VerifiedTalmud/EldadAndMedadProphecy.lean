import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17a:10. The first flag marks Moses’ death and the second Joshua’s bringing Israel into the land; the prophecy joins the two. The first flag marks Abba Ḥanin’s report and the second the first view. On his report they prophesied about the quail. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus, whom Abba Ḥanin transmits. -/
namespace Talmud.EldadAndMedadProphecy
open Catalog

def words : List String := ["ומה", "נבואה", "נתנבאו", "אמרו", "משה", "מת", "יהושע", "מכניס", "את", "ישראל", "לארץ", "אבא", "חנין", "אומר", "משום", "רבי", "אליעזר", "על", "עסקי", "שליו", "הן", "מתנבאים", "עלי", "שליו", "עלי", "שליו"]

abbrev succession (mosesDies joshuaLeads : Bool) := mosesDies && joshuaLeads
abbrev quailTopic (abbaHaninView firstView : Bool) := abbaHaninView && !firstView

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 2 = ["משה", "מת"]) else
  if p = «joshua» then decide ((words.drop 6).take 2 = ["יהושע", "מכניס"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 3 = ["משום", "רבי", "אליעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abba-hanan» then decide ((words.drop 11).take 2 = ["אבא", "חנין"]) else
  false

theorem textualCase (m j : Bool) :
    (participant «abba-hanan» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 7 = ["משה", "מת", "יהושע", "מכניס", "את", "ישראל", "לארץ"]) ∧
    (succession m j = true ↔ m = true ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases j <;> decide

theorem consequence (a : Bool) :
    (participant «abba-hanan» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 5 = ["על", "עסקי", "שליו", "הן", "מתנבאים"]) ∧
    (quailTopic true false = true ∧ quailTopic a true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EldadAndMedadProphecy
