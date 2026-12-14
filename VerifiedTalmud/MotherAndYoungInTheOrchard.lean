import VerifiedTalmud.Catalog
/-! 25a:8–9. The flags mark the mother animal, designation before the festival, and its being already caught. Rav Naḥman says the mother needs only designation, while the young, unable to be caught at once, needs proper trapping. The first flag marks a garden near the town, the second designation. Rav Naḥman bar Yitzḥak says both baraitot speak of the young: in a garden near the town designation suffices, in one far from it it does not; the model states that reading. ר"נ בר יצחק is Rav Naḥman bar Yitzḥak; the preceding רב נחמן is Rav Naḥman bar Ya’akov. -/
namespace Talmud.MotherAndYoungInTheOrchard
open Catalog

def paragraph8 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "הא", "בה", "הא", "באמה", "אמה", "בזמון", "סגי", "לה", "צידה", "מעליותא", "בעיא"]
def paragraph9 : List String := ["אלא", "אמר", "ר\"נ", "בר", "יצחק", "אידי", "ואידי", "בדידה", "הא", "בגנה", "הסמוכה", "לעיר", "הא", "בגנה", "שאינה", "סמוכה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev permittedBy (mother designated caught : Bool) := if mother then designated else caught
abbrev youngPermitted (nearCity designated : Bool) := nearCity && designated

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 19).take 2 = ["בר", "יצחק"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 7 = ["אמה", "בזמון", "סגי", "לה", "צידה", "מעליותא", "בעיא"]) ∧
    (permittedBy true true c = true ∧ permittedBy false d true = true ∧ permittedBy false d false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (d n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 24).take 7 = ["הא", "בגנה", "הסמוכה", "לעיר", "הא", "בגנה", "שאינה"]) ∧
    (youngPermitted true true = true ∧ youngPermitted false d = false ∧ youngPermitted n false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.MotherAndYoungInTheOrchard
