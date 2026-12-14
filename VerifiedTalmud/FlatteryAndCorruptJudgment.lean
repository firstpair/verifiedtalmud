import VerifiedTalmud.Catalog
/-! 41b:7–9. The first flag says flattery prevails, the second that one’s deeds are in fact greater. Once flattery prevails, no one can tell another that his deeds are greater. The first flag says it is this world, the second that the one flattered is wicked. Jacob’s words to Esau show it. Rabbi Yehuda of the West, or Rabbi Shimon ben Pazi, who derives the same from Isaiah, is left unnamed because the attribution is in doubt. -/
namespace Talmud.FlatteryAndCorruptJudgment
open Catalog

def paragraph7 : List String := ["אמר", "ר'", "שמעון", "בן", "חלפתא", "מיום", "שגבר", "אגרופה", "של", "חנופה", "נתעוותו", "הדינין", "ונתקלקלו", "המעשים", "ואין", "אדם", "יכול", "לומר", "לחבירו", "מעשי", "גדולים", "ממעשיך"]
def paragraph8 : List String := ["דרש", "ר'", "יהודה", "בר", "מערבא", "ואיתימא", "ר'", "שמעון", "בן", "פזי", "מותר", "להחניף", "לרשעים", "בעולם", "הזה", "שנאמר", "(ישעיהו", "לב,", "ה)", "לא", "יקרא", "עוד", "לנבל", "נדיב", "ולכילי", "לא", "יאמר", "שוע", "מכלל", "דבעולם", "הזה", "שרי"]
def paragraph9 : List String := ["ר'", "שמעון", "בן", "לקיש", "אמר", "מהכא", "(בראשית", "לג,", "י)", "כראות", "פני", "אלהים", "ותרצני"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev canRebuke (flatteryPrevails deedsGreater : Bool) := !flatteryPrevails && deedsGreater
abbrev flatteryPermitted (thisWorld wicked : Bool) := thisWorld && wicked

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((words.drop 0).take 5 = ["אמר", "ר'", "שמעון", "בן", "חלפתא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 54).take 5 = ["ר'", "שמעון", "בן", "לקיש", "אמר"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 8 = ["ואין", "אדם", "יכול", "לומר", "לחבירו", "מעשי", "גדולים", "ממעשיך"]) ∧
    (canRebuke f d = true ↔ f = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (t w : Bool) :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 4 = ["כראות", "פני", "אלהים", "ותרצני"]) ∧
    (flatteryPermitted t w = true ↔ t = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

end Talmud.FlatteryAndCorruptJudgment
