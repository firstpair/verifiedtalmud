import VerifiedTalmud.Catalog
/-! 92a:6. The three ministering angels over the nations (sarei goyim), playing on sarigim; ministers are numbered 0, 1, 2. First argument: the minister’s index; second flag: the plea is in Israel’s favour. Each of the three pleads for Israel in every generation. -/
namespace Talmud.ThreeMinistersOfTheNations
open Catalog

def words : List String := ["רבא", "אמר", "אלו", "שלשה", "שרי", "גוים", "שמלמדים", "זכות", "על", "ישראל", "בכל", "דור", "ודור"]

abbrev ministers : Nat := 3
abbrev pleads (minister : Nat) (forIsrael : Bool) : Bool := decide (minister < ministers) && forIsrael

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["אלו", "שלשה", "שרי", "גוים"]) ∧
    (pleads 0 true = true ∧ pleads 2 true = true ∧ pleads 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 7 = ["שמלמדים", "זכות", "על", "ישראל", "בכל", "דור", "ודור"]) ∧
    (pleads 1 true = true ∧ pleads 1 false = false ∧ pleads 5 f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeMinistersOfTheNations
