import VerifiedTalmud.Catalog
/-! 90b:16–17. The flags mark that the soul is excised in this world and that its iniquity still remains. If iniquity remains after excision here, it must be borne in the World-to-Come. The flags mark the doubled verb and the reply that the Torah speaks in human language. Abaye: that reply would defeat a proof from the doubled verb. -/
namespace Talmud.WhyNotHikkaretTikkaret
open Catalog

def paragraph16 : List String := ["תניא", "א\"ר", "אליעזר", "בר'", "יוסי", "בדבר", "זה", "זייפתי", "ספרי", "מינים", "שהיו", "אומרים", "אין", "תחיית", "המתים", "מן", "התורה", "אמרתי", "להן", "זייפתם", "תורתכם", "ולא", "העליתם", "בידכם", "כלום", "שאתם", "אומרים", "אין", "תחיית", "המתים", "מן", "התורה", "הרי", "הוא", "אומר", "(במדבר", "טו,", "לא)", "הכרת", "תכרת", "הנפש", "ההיא", "עונה", "בה", "הכרת", "תכרת", "בעולם", "הזה", "עונה", "בה", "לאימת", "לאו", "לעולם", "הבא"]
def paragraph17 : List String := ["א\"ל", "רב", "פפא", "לאביי", "ולימא", "להו", "תרוייהו", "מהכרת", "תכרת", "אינהו", "הוו", "אמרי", "ליה", "דברה", "תורה", "כלשון", "בני", "אדם"]

def words : List String := paragraph16 ++ paragraph17
abbrev worldToCome (excisedHere iniquityRemains : Bool) : Bool := excisedHere && iniquityRemains
abbrev provesTwo (doubleVerb humanLanguage : Bool) : Bool := doubleVerb && !humanLanguage

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 54).take 4 = ["א\"ל", "רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 55).take 4 = ["רב", "פפא", "לאביי", "ולימא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 48).take 6 = ["עונה", "בה", "לאימת", "לאו", "לעולם", "הבא"]) ∧
    (worldToCome true true = true ∧ worldToCome e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 67).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (provesTwo true true = false ∧ provesTwo true false = true ∧ provesTwo false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhyNotHikkaretTikkaret
