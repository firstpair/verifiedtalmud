import VerifiedTalmud.Catalog
/-! 49a:6. The flags mark that the father has died and that the child is a daughter. She is sustained from his estate only after his death. The flag marks that the father has died. As the sons inherit only after death, so the daughters are sustained only after death. -/
namespace Talmud.DaughtersSustainedAfterDeath
open Catalog

def words : List String := ["מתני׳", "האב", "אינו", "חייב", "במזונות", "בתו", "זה", "מדרש", "דרש", "רבי", "אלעזר", "בן", "עזריה", "לפני", "חכמים", "בכרם", "ביבנה", "הבנים", "יירשו", "והבנות", "יזונו", "מה", "הבנים", "אינן", "יורשין", "אלא", "לאחר", "מיתת", "האב", "אף", "הבנות", "אין", "ניזונות", "אלא", "לאחר", "מיתת", "אביהן:"]

abbrev sustained (fatherDead daughter : Bool) : Bool := fatherDead && daughter
abbrev inherits (fatherDead son : Bool) : Bool := fatherDead && son

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 8).take 5 = ["דרש", "רבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 5 = ["האב", "אינו", "חייב", "במזונות", "בתו"]) ∧
    (sustained false d = false ∧ sustained true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 17).take 4 = ["הבנים", "יירשו", "והבנות", "יזונו"]) ∧
    (sustained f true = inherits f true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DaughtersSustainedAfterDeath
