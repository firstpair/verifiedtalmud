import VerifiedTalmud.Catalog
/-! 10a:11. Use the tannaitic attribution. Fix two signers, one Samaritan and one Jew. True marks a Jewish signer. Test the stated qualification only, without drawing conclusions about other documents. -/
namespace Talmud.LastSignatureInTheSamaritanCase
open Catalog

def words : List String := ["לעולם", "רבי", "אלעזר", "וכגון", "דחתים", "ישראל", "לבסוף"]

abbrev fitsAnswer (firstJew lastJew : Bool) := (!firstJew && lastJew)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 7 = ["לעולם", "רבי", "אלעזר", "וכגון", "דחתים", "ישראל", "לבסוף"]) ∧
    (fitsAnswer j (!j) = true ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 3).take 4 = ["וכגון", "דחתים", "ישראל", "לבסוף"]) ∧
    (fitsAnswer j (!j) ≠ fitsAnswer (!j) j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.LastSignatureInTheSamaritanCase
