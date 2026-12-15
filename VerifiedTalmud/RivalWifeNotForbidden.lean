import VerifiedTalmud.Catalog
/-! 112a:7–8. First flag: the levirate marriage is presumed consummated; second: the court demands ḥalitza because the woman denies it. Hon son of Rav Naḥman has no catalog entry and is left unnamed. The same flags. The presumption of consummation stands; the ḥalitza demanded because of her denial binds only her, so the rival wife is not forbidden. -/
namespace Talmud.RivalWifeNotForbidden
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "הון", "בריה", "דרב", "נחמן", "מדרב", "נחמן", "צרתה", "מהו"]
def paragraph8 : List String := ["אמר", "ליה", "וכי", "מפני", "שאנו", "כופין", "ומבקשין", "תיאסר", "צרה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev rivalForbidden (presumedConsummated halitzaDemanded : Bool) : Bool := !presumedConsummated && halitzaDemanded

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 2 = ["צרתה", "מהו"]) ∧
    (rivalForbidden false true = true ∧ rivalForbidden true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 6 = ["וכי", "מפני", "שאנו", "כופין", "ומבקשין", "תיאסר"]) ∧
    (rivalForbidden true true = false ∧ rivalForbidden false false = false ∧ rivalForbidden true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RivalWifeNotForbidden
