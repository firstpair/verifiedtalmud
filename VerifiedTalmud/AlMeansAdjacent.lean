import VerifiedTalmud.Catalog
/-! 37a:9–10. The first flag marks Rabbi’s view, the second the Levites. In the first view the Levites stood below and the tribes on the mountains; Rabbi (Yehuda HaNasi) has both groups below. The second flag marks a verse where “on” cannot be literal: the curtain screened the Ark but did not lie on it. There “al” means adjacent, and Rabbi reads it so for the frankincense as well. -/
namespace Talmud.AlMeansAdjacent
open Catalog

def paragraph9 : List String := ["רבי", "אומר", "אלו", "ואלו", "למטה", "הן", "עומדים", "הפכו", "פניהם", "כלפי", "הר", "גריזים", "ופתחו", "בברכה", "כלפי", "הר", "עיבל", "ופתחו", "בקללה", "מאי", "(דברים", "כז,", "יב)", "על", "על", "בסמוך"]
def paragraph10 : List String := ["כדתניא", "(ויקרא", "כד,", "ז)", "ונתת", "על", "המערכת", "לבונה", "זכה", "רבי", "אומר", "על", "בסמוך", "אתה", "אומר", "על", "בסמוך", "או", "אינו", "אלא", "על", "ממש", "כשהוא", "אומר", "(שמות", "מ,", "ג)", "וסכות", "על", "הארון", "הוי", "אומר", "על", "בסמוך"]

def words : List String := paragraph9 ++ paragraph10
abbrev onMountain (rabbiView isLevite : Bool) : Bool := !rabbiView && !isLevite
abbrev adjacentReading (rabbiView literalImpossible : Bool) : Bool := rabbiView || literalImpossible

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["רבי", "אומר", "אלו", "ואלו", "למטה", "הן", "עומדים"]) ∧
    (onMountain true l = false ∧ onMountain false true = false ∧ onMountain false false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 53).take 7 = ["וסכות", "על", "הארון", "הוי", "אומר", "על", "בסמוך"]) ∧
    (adjacentReading r true = true ∧ adjacentReading true l = true ∧ adjacentReading false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.AlMeansAdjacent
