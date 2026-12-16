import VerifiedTalmud.Catalog
/-! 7a:8–9. The first reply limits the stated effect of the frontplate to the individual offering. The communal case may have a separate basis. It includes communal offerings that have no fixed time. A fixed-time communal offering is outside this account of the frontplate on both readings. -/
namespace Talmud.TwoRepliesConcerningTheFrontplate
open Catalog

def paragraph8 : List String := ["ת\"ש", "על", "מה", "הציץ", "מרצה", "על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "בין", "ביחיד", "בין", "בציבור", "ואי", "ס\"ד", "טומא'", "היתר", "היא", "בציבור", "למה", "לי", "לרצויי"]
def paragraph9 : List String := ["אמ'", "לך", "רב", "נחמן", "כי", "קתני", "הציץ", "מרצה", "אדיחיד", "ואיבעית", "אימא", "אפי'", "תימא", "בציבור", "בהנך", "דלא", "קביע", "לה", "זמן"]

def words : List String := paragraph8 ++ paragraph9
abbrev applies128 (second communal fixed : Bool) := !communal || (second && !fixed)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 35).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 4 = ["בין", "ביחיד", "בין", "בציבור"] ∧
     (words.drop 33).take 9 = ["אמ'", "לך", "רב", "נחמן", "כי", "קתני", "הציץ", "מרצה", "אדיחיד"]) ∧
    (applies128 false c f = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (c f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 42).take 10 = ["ואיבעית", "אימא", "אפי'", "תימא", "בציבור", "בהנך", "דלא", "קביע", "לה", "זמן"]) ∧
    (applies128 true c f ≠ applies128 false c f ↔ c = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.TwoRepliesConcerningTheFrontplate
