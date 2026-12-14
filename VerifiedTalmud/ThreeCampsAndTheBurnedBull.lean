import VerifiedTalmud.Catalog
/-! 105b:13–14. The first flag marks leaving one camp, the second leaving all three; the verse about garments speaks of one camp, so leaving one camp suffices. The first flag marks a place beyond the three camps, the second beyond the first camp; burning is beyond the three camps, which is beyond the first as well. -/
namespace Talmud.ThreeCampsAndTheBurnedBull
open Catalog

def paragraph13 : List String := ["יצאו", "אלו", "ואלו:", "מה\"מ", "דת\"ר", "להלן", "הוא", "אומר", "חוץ", "לג'", "מחנות", "כאן", "למחנה", "אחת", "לומר", "לך", "כיון", "שיצא", "חוץ", "למחנה", "אחת", "מטמא", "בגדים"]
def paragraph14 : List String := ["והיא", "גופה", "מנלן", "דת\"ר", "(ויקרא", "ד,", "יב)", "והוציא", "את", "כל", "הפר", "אל", "מחוץ", "למחנה", "חוץ", "לג'", "מחנות", "אתה", "אומר", "חוץ", "לג'", "מחנות", "או", "אינו", "אלא", "מחנה", "אחת"]

def words : List String := paragraph13 ++ paragraph14
abbrev garmentsDefiled (leftOneCamp leftThree : Bool) := leftOneCamp || leftThree
abbrev burnedAtPlace (beyondThree beyondOne : Bool) := beyondThree && beyondOne

theorem textualCase (t : Bool) :
    ((words.drop 16).take 7 = ["כיון", "שיצא", "חוץ", "למחנה", "אחת", "מטמא", "בגדים"]) ∧
    (garmentsDefiled true t = true ∧ garmentsDefiled false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    ((words.drop 30).take 7 = ["והוציא", "את", "כל", "הפר", "אל", "מחוץ", "למחנה"]) ∧
    (burnedAtPlace true true = true ∧ burnedAtPlace false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThreeCampsAndTheBurnedBull
