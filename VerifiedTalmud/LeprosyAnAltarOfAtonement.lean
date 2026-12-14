import VerifiedTalmud.Catalog
/-! 5b:4–6. The flags mark leprosy and suffering over children. Either one is not an affliction of love. The flags mark that leprosy atones and that it is an affliction of love. It atones like an altar, yet it is not an affliction of love. -/
namespace Talmud.LeprosyAnAltarOfAtonement
open Catalog

def paragraph4 : List String := ["א\"ר", "יוחנן", "נגעים", "ובנים", "אינן", "יסורין", "של", "אהבה"]
def paragraph5 : List String := ["ונגעים", "לא", "והתניא", "כל", "מי", "שיש", "בו", "אחד", "מארבעה", "מראות", "נגעים", "הללו", "אינן", "אלא", "מזבח", "כפרה"]
def paragraph6 : List String := ["מזבח", "כפרה", "הוו", "יסורין", "של", "אהבה", "לא", "הוו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev ofLove (leprosy children : Bool) : Bool := !leprosy && !children
abbrev leprosyIs (atonement love : Bool) : Bool := atonement && !love

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["א\"ר", "יוחנן", "נגעים"]) else
  false

theorem textualCase (l c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["נגעים", "ובנים", "אינן", "יסורין", "של", "אהבה"]) ∧
    (ofLove true c = false ∧ ofLove l true = false ∧ ofLove false false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

theorem consequence (a l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 8 = ["מזבח", "כפרה", "הוו", "יסורין", "של", "אהבה", "לא", "הוו"]) ∧
    (leprosyIs true false = true ∧ (leprosyIs a l = true → a = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.LeprosyAnAltarOfAtonement
