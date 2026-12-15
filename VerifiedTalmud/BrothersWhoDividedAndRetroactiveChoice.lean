import VerifiedTalmud.Catalog
/-! 37b:16–18. The first flag says retroactive designation applies, the second that the Jubilee has come. Without retroactive designation each brother is a purchaser of the other’s share, so the shares return at the Jubilee. The tradent רב אסי is left unnamed, since the title does not settle whether the Babylonian Rav Asi or Rabbi Asi is meant. The first flag says the matter is rabbinic, the second that a contrary teaching applies to it. The proposal has Rabbi Yoḥanan accept retroactive designation only in rabbinic matters, and Ayo’s teaching on eiruv challenges even that. Ayo has no catalog entry and is left unnamed. -/
namespace Talmud.BrothersWhoDividedAndRetroactiveChoice
open Catalog

def paragraph16 : List String := ["ומי", "אית", "ליה", "לר'", "יוחנן", "ברירה", "והאמר", "רב", "אסי", "א\"ר", "יוחנן", "האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]
def paragraph17 : List String := ["וכי", "תימא", "כי", "לית", "ליה", "לרבי", "יוחנן", "ברירה", "בדאורייתא", "אבל", "בדרבנן", "אית", "ליה"]
def paragraph18 : List String := ["ובדרבנן", "מי", "אית", "ליה", "והתני", "איו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev returnsAtJubilee (retroactive jubilee : Bool) : Bool := !retroactive && jubilee
abbrev acceptsRetroactive (rabbinic contrary : Bool) : Bool := rabbinic && !contrary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 3 = ["לרבי", "יוחנן", "ברירה"]) else
  false

theorem textualCase (r j : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]) ∧
    (returnsAtJubilee r j = true ↔ r = false ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases j <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 6 = ["ובדרבנן", "מי", "אית", "ליה", "והתני", "איו"]) ∧
    (acceptsRetroactive r c = true ↔ r = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.BrothersWhoDividedAndRetroactiveChoice
