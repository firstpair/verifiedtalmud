import VerifiedTalmud.Catalog
/-! 91b:12–13. The first flag marks a communal offering, the second Aaron’s ram, an individual offering; the verse includes the latter. One might say that verse covers only communal offerings, not an individual’s. -/
namespace Talmud.RamOfAaronWithLibations
open Catalog

def paragraph12 : List String := ["לאיל", "למה", "לי", "אמר", "רב", "ששת", "לרבות", "אילו", "של", "אהרן"]
def paragraph13 : List String := ["אילו", "של", "אהרן", "מבמועדיכם", "נפקא", "סלקא", "דעתך", "אמינא", "הני", "מילי", "דצבור", "אבל", "דיחיד", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev libationsIncluded (communal aaronsRam : Bool) : Bool := communal || aaronsRam

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 5).take 1 = ["ששת"]) else
  if p = «aaron» then decide ((words.drop 9).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 6).take 4 = ["לרבות", "אילו", "של", "אהרן"]) ∧
    (libationsIncluded false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 18).take 6 = ["הני", "מילי", "דצבור", "אבל", "דיחיד", "לא"]) ∧
    (libationsIncluded true false = true ∧ libationsIncluded false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamOfAaronWithLibations
