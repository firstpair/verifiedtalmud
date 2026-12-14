import VerifiedTalmud.Catalog
/-! 88a:3–5. Rabbi Yehuda ben Beteira says to Temple repair; the Sages say to the priests. The flags mark an unspecified dedication and following Rabbi Yehuda ben Beteira. Rabbi Meir says he pays its worth; the Sages say he said nothing. The flags mark an infant under a month and following Rabbi Meir. -/
namespace Talmud.ValuationsAndDedicationsInDispute
open Catalog

def paragraph3 : List String := ["דברי", "אלו", "הערכין", "והחרמים", "והקדישות", "הערכין", "בפלוגתא", "דר\"מ", "ורבנן", "דתנן", "המעריך", "פחות", "מבן", "חדש", "ר\"מ", "אומר", "נותן", "דמיו", "וחכמים", "אומרים", "לא", "אמר", "כלום"]
def paragraph4 : List String := ["החרמים", "בפלוגתא", "דרבי", "יהודה", "בן", "בתירה", "ורבנן", "דתנן", "ר'", "יהודה", "בן", "בתירה", "אומר", "סתם", "חרמים", "לבדק", "הבית", "שנאמר", "(ויקרא", "כז,", "כח)", "כל", "חרם", "קדש", "קדשים", "הוא", "לה'"]
def paragraph5 : List String := ["וחכמים", "אומרים", "סתם", "חרמים", "לכהן", "שנאמר", "(ויקרא", "כז,", "כא)", "כשדה", "החרם", "לכהן", "תהיה", "אחוזתו", "אם", "כן", "מה", "תלמוד", "לומר", "קדש", "קדשים", "הוא", "לה'", "שחל", "על", "קדשי", "קדשים", "ועל", "קדשים", "קלים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev toTempleRepair (unspecified followsBeteira : Bool) := unspecified && followsBeteira
abbrev paysForInfant (underMonth followsMeir : Bool) := !underMonth || followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["ר\"מ", "אומר", "נותן"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 32).take 4 = ["יהודה", "בן", "בתירה", "אומר"]) else
  false

theorem textualCase (u b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 36).take 4 = ["סתם", "חרמים", "לבדק", "הבית"]) ∧
    (toTempleRepair u b = true ↔ (u = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 10).take 4 = ["המעריך", "פחות", "מבן", "חדש"]) ∧
    (paysForInfant true m = m ∧ paysForInfant false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ValuationsAndDedicationsInDispute
