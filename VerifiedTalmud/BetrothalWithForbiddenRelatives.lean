import VerifiedTalmud.Catalog
/-! 68a:3–4. Severity is a number; the yevama’s ordinary prohibition is the floor at which betrothal already fails, so it fails a fortiori for anything graver. The first flag marks a union under an ordinary prohibition, the second one punished by excision. The verse speaks of such a hated marriage as valid, so betrothal takes effect under ordinary prohibitions. -/
namespace Talmud.BetrothalWithForbiddenRelatives
open Catalog

def paragraph3 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "אתיא", "בק\"ו", "מיבמה", "ומה", "יבמה", "שהיא", "בלאו", "לא", "תפסי", "בה", "קידושין", "חייבי", "מיתות", "וחייבי", "כריתות", "לא", "כל", "שכן", "אי", "הכי", "שאר", "חייבי", "לאוין", "נמי"]
def paragraph4 : List String := ["אמר", "רב", "פפא", "חייבי", "לאוין", "בהדיא", "כתיב", "בהו", "(דברים", "כא,", "טו)", "כי", "תהיין", "לאיש", "שתי", "נשים", "האחת", "אהובה", "והאחת", "שנואה", "וכי", "יש", "שנואה", "לפני", "המקום", "ואהובה", "לפני", "המקום", "אלא", "אהובה", "אהובה", "בנישואיה", "שנואה", "שנוא'", "בנישואיה", "וקאמר", "רחמנא", "כי", "תהיין"]

def words : List String := paragraph3 ++ paragraph4
abbrev ineffective (severity floor : Nat) : Prop := floor ≤ severity
abbrev effective (ordinaryLav karet : Bool) := ordinaryLav && !karet

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 4 = ["אמר", "רב", "פפא", "חייבי"]) else
  false

theorem textualCase (y f s : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 8 = ["ומה", "יבמה", "שהיא", "בלאו", "לא", "תפסי", "בה", "קידושין"]) ∧
    (ineffective y f → y < s → ineffective s f) := by
  refine ⟨by decide, ?_⟩
  unfold ineffective
  omega

theorem consequence (o : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 61).take 7 = ["שנואה", "שנוא'", "בנישואיה", "וקאמר", "רחמנא", "כי", "תהיין"]) ∧
    (effective true false = true ∧ effective o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BetrothalWithForbiddenRelatives
