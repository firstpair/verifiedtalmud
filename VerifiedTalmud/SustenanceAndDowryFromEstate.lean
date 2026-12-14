import VerifiedTalmud.Catalog
/-! 68b:12–13. The first flag marks land, property with a guarantee; the second selects Rabbi’s view, which also includes movable property. Instruction 1 is a will that withholds something; the flag marks a dowry rather than sustenance. Sustenance is a stipulation of the marriage contract; the dowry is not. -/
namespace Talmud.SustenanceAndDowryFromEstate
open Catalog

def paragraph12 : List String := ["לרבי", "אידי", "ואידי", "מיגבא", "גביא", "דתניא", "אחד", "נכסים", "שיש", "להן", "אחריות", "ואחד", "נכסים", "שאין", "להן", "אחריות", "מוציאין", "למזון", "האשה", "ולבנות", "דברי", "רבי"]
def paragraph13 : List String := ["אלא", "מאי", "פרנסה", "אינה", "כתנאי", "כתובה", "לכדתניא", "האומר", "אל", "יזונו", "בנותיו", "מנכסיו", "אין", "שומעין", "לו", "אל", "יתפרנסו", "בנותיו", "מנכסיו", "שומעין", "לו", "שהפרנסה", "אינה", "כתנאי", "כתובה"]

def words : List String := paragraph12 ++ paragraph13
abbrev collectsFrom (guaranteed rabbiView : Bool) : Bool := guaranteed || rabbiView
abbrev heeded (instruction : Nat) (dowry : Bool) : Bool := instruction == 1 && dowry

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 14 = ["אחד", "נכסים", "שיש", "להן", "אחריות", "ואחד", "נכסים", "שאין", "להן", "אחריות", "מוציאין", "למזון", "האשה", "ולבנות"]) ∧
    (collectsFrom g true = true ∧ collectsFrom false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 14 = ["האומר", "אל", "יזונו", "בנותיו", "מנכסיו", "אין", "שומעין", "לו", "אל", "יתפרנסו", "בנותיו", "מנכסיו", "שומעין", "לו"]) ∧
    (heeded 1 d = d ∧ heeded 0 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SustenanceAndDowryFromEstate
