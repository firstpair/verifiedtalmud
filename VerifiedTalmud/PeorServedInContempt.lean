import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:13–14. The first flag marks an act of the kind by which Peor is served. The attendants praise the act as service. The ruling treats the customary act as worship whatever the intention. -/
namespace Talmud.PeorServedInContempt
open Catalog

def paragraph13 : List String := ["ת\"ר", "מעשה", "בסבטא", "בן", "אלס", "שהשכיר", "חמורו", "לנכרית", "אחת", "כיון", "שהגיעה", "לפעור", "אמרה", "לו", "המתן", "עד", "שאכנס", "ואצא", "לאחר", "שיצאה", "אמר", "לה", "אף", "את", "המתיני", "עד", "שאכנס", "ואצא", "אמרה", "לו", "ולא", "יהודי", "אתה", "אמר", "לה", "ומאי", "איכפת", "ליך", "נכנס", "פער", "בפניו", "וקינח", "בחוטמו", "והיו", "משרתי", "ע\"ז", "מקלסין", "לו", "ואומרים", "מעולם", "לא", "היה", "אדם", "שעבדו", "לזו", "בכך"]
def paragraph14 : List String := ["הפוער", "עצמו", "לבעל", "פעור", "הרי", "זה", "עבודתו", "אע\"ג", "דמיכוין", "לביזוי", "הזורק", "אבן", "למרקוליס", "זו", "היא", "עבודתו", "אע\"ג", "דמיכוין", "למירגמיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev worship (usualRite contempt : Bool) := usualRite

def inPassage (p : Person) : Bool :=
  if p = «sabta-b-alas» then decide ((words.drop 2).take 3 = ["בסבטא", "בן", "אלס"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «sabta-b-alas» = true ∧
     (words.drop 49).take 7 = ["מעולם", "לא", "היה", "אדם", "שעבדו", "לזו", "בכך"]) ∧
    (worship true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «sabta-b-alas» = true ∧
     (words.drop 56).take 7 = ["הפוער", "עצמו", "לבעל", "פעור", "הרי", "זה", "עבודתו"] ∧
     (words.drop 64).take 2 = ["דמיכוין", "לביזוי"]) ∧
    (worship r c = worship r (!c)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.PeorServedInContempt
