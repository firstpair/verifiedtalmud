import VerifiedTalmud.Catalog
/-! 72b:15–16. Status 2 is consecrated, 1 consecrated and not consecrated, 0 not consecrated. The loaves are consecrated only when both slaughter and sprinkling are for their sake. -/
namespace Talmud.LoavesConsecratedBySlaughter
open Catalog

def paragraph15 : List String := ["שחטן", "שלא", "לשמן", "וזרק", "דמן", "שלא", "לשמן", "לא", "קדש", "הלחם", "שחטן", "לשמן", "וזרק", "דמן", "שלא", "לשמן", "הלחם", "קדוש", "ואינו", "קדוש", "דברי", "רבי"]
def paragraph16 : List String := ["ר'", "אלעזר", "בר'", "שמעון", "אומר", "לעולם", "אינו", "קדוש", "עד", "שישחוט", "לשמן", "ויזרוק", "דמן", "לשמן"]

def words : List String := paragraph15 ++ paragraph16
abbrev breadStatus (slaughteredForSake sprinkledForSake rabbiView : Bool) : Nat := if slaughteredForSake && sprinkledForSake then 2 else if slaughteredForSake && rabbiView then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 1 = ["רבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 23).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 12 = ["שחטן", "לשמן", "וזרק", "דמן", "שלא", "לשמן", "הלחם", "קדוש", "ואינו", "קדוש", "דברי", "רבי"]) ∧
    (breadStatus false false true = 0 ∧ breadStatus true false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 27).take 9 = ["לעולם", "אינו", "קדוש", "עד", "שישחוט", "לשמן", "ויזרוק", "דמן", "לשמן"]) ∧
    (breadStatus true false false = 0 ∧ breadStatus true true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoavesConsecratedBySlaughter
