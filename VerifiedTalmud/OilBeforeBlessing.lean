import VerifiedTalmud.Catalog
/-! 53b:31–32. Hold clean hands fixed as a common prerequisite for comparison. The two positions part company only when oil is missing and the hands are clean. The sequence transmitted in Rav’s name or as a teaching includes oil. With oil supplied, observing the sequence cannot distinguish the two conditions. -/
namespace Talmud.OilBeforeBlessing
open Catalog

def paragraph31 : List String := ["ת\"ר", "שמן", "מעכב", "את", "הברכה", "דברי", "רבי", "זילאי", "רבי", "זיואי", "אומר", "אינו", "מעכב", "רבי", "אחא", "אומר", "שמן", "טוב", "מעכב", "ר'", "זוהמאי", "אומר", "כשם", "שמזוהם", "פסול", "לעבודה", "כך", "ידים", "מזוהמות", "פסולות", "לברכה"]
def paragraph32 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אנא", "לא", "זילאי", "ולא", "זיואי", "ולא", "זוהמאי", "ידענא", "אלא", "מתניתא", "ידענא", "דאמר", "רב", "יהודה", "אמר", "רב", "ואמרי", "לה", "במתניתא", "תנא", "(ויקרא", "כ,", "ז)", "והתקדשתם", "אלו", "מים", "ראשונים", "והייתם", "קדושים", "אלו", "מים", "אחרונים", "כי", "קדוש", "זה", "שמן", "אני", "יי'", "אלהיכם", "זו", "ברכה:"]

def words : List String := paragraph31 ++ paragraph32
abbrev oilRequired (oil clean : Bool) := clean && oil
abbrev oilOptional (_ clean : Bool) := clean

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 49).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 32).take 1 = ["רב"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 4 = ["שמן", "מעכב", "את", "הברכה"] ∧
     (words.drop 11).take 2 = ["אינו", "מעכב"]) ∧
    (oilRequired o c ≠ oilOptional o c ↔ o = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 5 = ["דאמר", "רב", "יהודה", "אמר", "רב"] ∧
     (words.drop 68).take 4 = ["כי", "קדוש", "זה", "שמן"] ∧
     (words.drop 75).take 2 = ["זו", "ברכה:"]) ∧
    (oilRequired true c = oilOptional true c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OilBeforeBlessing
