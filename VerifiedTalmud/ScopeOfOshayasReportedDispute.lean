import VerifiedTalmud.Catalog
/-! 74b:2. Rabbi Elazar reports Rabbi Oshaya’s restriction concerning the live fetus. Among the three topics named here only independent slaughter remains in scope. The suggestion lists fat and the sciatic nerve. The following discussion questions whose fat is meant, so no independent ruling on the fetus’s fat is assumed. -/
namespace Talmud.ScopeOfOshayasReportedDispute
open Catalog

def words : List String := ["גמ׳", "א\"ר", "אלעזר", "א\"ר", "אושעיא", "לא", "הילכו", "בו", "אלא", "על", "עסקי", "שחיטה", "בלבד", "למעוטי", "מאי", "למעוטי", "חלבו", "וגידו"]

inductive Topic163 where | slaughter | fat | nerve deriving DecidableEq
abbrev disputed163 (t : Topic163) := t == .slaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["אושעיא"]) else
  false

theorem textualCase (t : Topic163) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 1).take 12 = ["א\"ר", "אלעזר", "א\"ר", "אושעיא", "לא", "הילכו", "בו", "אלא", "על", "עסקי", "שחיטה", "בלבד"]) ∧
    (disputed163 t = true ↔ t = .slaughter) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Topic163) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 5 = ["למעוטי", "מאי", "למעוטי", "חלבו", "וגידו"]) ∧
    (disputed163 t = false ↔ t = .fat ∨ t = .nerve) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ScopeOfOshayasReportedDispute
