import VerifiedTalmud.Catalog
/-! 53b:12, 53b:16. For the proposed distinction on unwitting acts, represent the further reason that people already distance themselves from idolatry. It changes the answer only in the class for which the fine would otherwise be imposed. Rabbi Meir explains the salience of the Sabbatical Year by counting years and the continuation distinguishes weekdays. Compare the inverted schedule of Rabbi Yehuda. Both require uprooting for deliberate planting, and differ in each accidental case. -/
namespace Talmud.TwoReasonsForAnExceptionalFine
open Catalog

def paragraph12 : List String := ["דר'", "יהודה", "אדר'", "יהודה", "לא", "קשיא", "כי", "לא", "קניס", "בדרבנן", "בדאורייתא", "קניס", "והא", "מנסך", "דאורייתא", "ולא", "קניס", "משום", "חומרא", "דעבודת", "כוכבים", "מיבדל", "בדילי", "מיניה"]
def paragraph16 : List String := ["אלא", "התם", "כדקתני", "טעמא", "א\"ר", "מאיר", "מפני", "מה", "אני", "אומר", "בשבת", "בשוגג", "יקיים", "במזיד", "יעקר", "ובשביעית", "בין", "בשוגג", "בין", "במזיד", "יעקר", "מפני", "שישראל", "מונין", "לשביעית"]
def context54ap1 : List String := ["ואין", "מונין", "לשבתות"]
def context53bp14 : List String := ["רבי", "יהודה", "אומר", "בשביעית", "בשוגג", "יקיים", "במזיד", "יעקר", "ובשבת", "בין", "בשוגג", "בין", "במזיד", "יעקר"]
def words : List String := paragraph12 ++ paragraph16

def fine (torah shunned : Bool) := torah && !shunned
def uproot (meir seventh deliberate : Bool) := deliberate || meir == seventh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["דר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 29).take 3 = ["מאיר", "מפני", "מה"]) else
  false

theorem libation (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["כי", "לא", "קניס", "בדרבנן", "בדאורייתא", "קניס"] ∧
     (words.drop 17).take 7 = ["משום", "חומרא", "דעבודת", "כוכבים", "מיבדל", "בדילי", "מיניה"]) ∧
    (fine t false ≠ fine t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem planting (s d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context54ap1.drop 0).take 3 = ["ואין", "מונין", "לשבתות"] ∧
     (context53bp14.drop 8).take 6 = ["ובשבת", "בין", "בשוגג", "בין", "במזיד", "יעקר"] ∧
     (words.drop 34).take 5 = ["בשבת", "בשוגג", "יקיים", "במזיד", "יעקר"] ∧
     (words.drop 39).take 10 = ["ובשביעית", "בין", "בשוגג", "בין", "במזיד", "יעקר", "מפני", "שישראל", "מונין", "לשביעית"]) ∧
    (uproot true s d ≠ uproot false s d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TwoReasonsForAnExceptionalFine
