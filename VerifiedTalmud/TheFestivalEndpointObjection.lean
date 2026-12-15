import VerifiedTalmud.Catalog
/-! 66a:14–15. Number Passover days from one and extend the numbering to the next day. Leave Rabbi Yehuda ben Beteira unnumbered. Exhibit the ambiguity in the first objection. The observation about Rabbi Yosei introduces an additional argument of his own. -/
namespace Talmud.TheFestivalEndpointObjection
open Catalog

def paragraph14 : List String := ["אי", "מדר'", "יהודה", "בן", "בתירא", "ממאי", "דביו\"ט", "ראשון", "קאי", "דלמא", "ביו\"ט", "אחרון", "קאי"]
def paragraph15 : List String := ["ר'", "יוסי", "נמי", "חזי", "ליה", "פירכא", "והיינו", "דקאמר", "ועוד"]

def words : List String := paragraph14 ++ paragraph15
abbrev possibleDay (d : Nat) : Prop := d = 1 ∨ d = 7
abbrev following (d : Nat) := d + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 1 = ["יוסי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 8 = ["ממאי", "דביו\"ט", "ראשון", "קאי", "דלמא", "ביו\"ט", "אחרון", "קאי"]) ∧
    (possibleDay d ↔ following d = 2 ∨ following d = 8) := by
  refine ⟨by decide, ?_⟩
  unfold possibleDay following
  omega

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 4 = ["דלמא", "ביו\"ט", "אחרון", "קאי"] ∧
     (words.drop 13).take 9 = ["ר'", "יוסי", "נמי", "חזי", "ליה", "פירכא", "והיינו", "דקאמר", "ועוד"]) ∧
    (possibleDay 1 ∧ possibleDay 7 ∧ following 7 - following 1 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFestivalEndpointObjection
