import VerifiedTalmud.Catalog
/-! 102b:8–9. First flag: the question is about Torah-level impurity; second: it was resolved. His dilemma on counting first and second degrees for the dry mass remains open. First flag: the case is about Torah law; second: about rabbinic law. Reish Lakish asked about Torah law, the other case is rabbinic, so they are not comparable. -/
namespace Talmud.ReishLakishsDryFlourDilemma
open Catalog

def paragraph8 : List String := ["תפשוט", "דבעי", "ריש", "לקיש", "צריד", "של", "מנחות", "מונין", "בו", "ראשון", "ושני", "או", "אין", "מונין", "בו", "ראשון", "ושני"]
def paragraph9 : List String := ["כי", "מיבעיא", "ליה", "לריש", "לקיש", "דאורייתא", "כי", "קאמרינן", "דרבנן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev dilemmaOpen (torahLevel resolved : Bool) : Bool := torahLevel && !resolved
abbrev comparable (torahLevel rabbinicLevel : Bool) : Bool := torahLevel == rabbinicLevel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 7 = ["צריד", "של", "מנחות", "מונין", "בו", "ראשון", "ושני"]) ∧
    (dilemmaOpen true false = true ∧ dilemmaOpen t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 6 = ["כי", "מיבעיא", "ליה", "לריש", "לקיש", "דאורייתא"]) ∧
    (comparable true false = false ∧ comparable a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReishLakishsDryFlourDilemma
