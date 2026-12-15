import VerifiedTalmud.Catalog
/-! 14a:14. Order the pair as oil and frankincense. Ordinary means the baseline offering described here. Among the three cases use grain and preparation together. The omer uses groats. -/
namespace Talmud.BarleyFlourAndOmerGroats
open Catalog

def words : List String := ["כל", "המנחות", "טעונות", "שמן", "ולבונה", "וזו", "אינה", "טעונה", "לא", "שמן", "ולא", "לבונה", "כל", "המנחות", "באות", "מן", "החטין", "וזו", "באה", "מן", "השעורין", "מנחת", "העומר", "אע\"פ", "שבאה", "מן", "השעורין", "היא", "היתה", "באה", "גרש", "וזו", "באה", "קמח", "ר\"ג", "אומר", "כשם", "שמעשיה", "מעשה", "בהמה", "כך", "קרבנה", "מאכל", "בהמה"]

inductive Offering where | ordinary | omer | sota deriving DecidableEq
abbrev barley (x : Offering) := x != .ordinary
abbrev groats (x : Offering) := x == .omer
abbrev additions (x : Offering) := if x == .sota then (false,false) else (true,true)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 34).take 2 = ["ר\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 12 = ["כל", "המנחות", "טעונות", "שמן", "ולבונה", "וזו", "אינה", "טעונה", "לא", "שמן", "ולא", "לבונה"]) ∧
    (additions .ordinary = (true,true) ∧ additions .sota = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Offering) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 21).take 13 = ["מנחת", "העומר", "אע\"פ", "שבאה", "מן", "השעורין", "היא", "היתה", "באה", "גרש", "וזו", "באה", "קמח"]) ∧
    (barley x = true ∧ groats x = false ↔ x = .sota) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BarleyFlourAndOmerGroats
