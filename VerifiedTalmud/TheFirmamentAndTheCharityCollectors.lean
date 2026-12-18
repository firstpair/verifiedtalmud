import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:13. The first gloss specifies both the judge and the standard of genuine truth in judgment. Those who lead many to righteousness are identified here with charity collectors. The gloss uses a plural demonstrative where the first uses a singular. -/
namespace Talmud.TheFirmamentAndTheCharityCollectors
open Catalog

def words : List String := ["(דניאל", "יב,", "ג)", "והמשכילים", "יזהירו", "כזוהר", "הרקיע", "וגו'", "(המשכילים", "יזהירו", "כזוהר", "הרקיע)", "זה", "דיין", "שדן", "דין", "אמת", "לאמתו", "(דניאל", "יב,", "ג)", "ומצדיקי", "הרבים", "ככוכבים", "לעולם", "ועד", "אלו", "גבאי", "צדקה"]

abbrev judge143 := (words.drop 12).take 6
abbrev collectors143 := words.drop 26


def participant (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 0).take 4 = ["(דניאל", "יב,", "ג)", "והמשכילים"]) else
  false

theorem textualCase  :
    (participant «daniel» = true) ∧
    (((words.drop 8).take 4 = ["(המשכילים", "יזהירו", "כזוהר", "הרקיע)"] ∧
     (words.drop 12).take 6 = ["זה", "דיין", "שדן", "דין", "אמת", "לאמתו"]) ∧
    (judge143.take 2 = ["זה","דיין"] ∧ judge143.drop 2 = ["שדן","דין","אמת","לאמתו"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «daniel» = true) ∧
    (((words.drop 21).take 5 = ["ומצדיקי", "הרבים", "ככוכבים", "לעולם", "ועד"] ∧
     (words.drop 26).take 3 = ["אלו", "גבאי", "צדקה"]) ∧
    (collectors143 = ["אלו","גבאי","צדקה"] ∧ judge143.head? ≠ collectors143.head?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirmamentAndTheCharityCollectors
