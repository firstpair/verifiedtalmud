import VerifiedTalmud.Catalog
/-! 143a:2–3. Shares are counted in halves of the gift. Rav Naḥman: half (1); Rav Sheshet: all (2). Rav Hamnuna says nothing passes; he is not linked because the name has several bearers. The bitter inner part is not fit, so one adds from the outer part. The flags mark taking from the bitter part and adding from the outer part. Rav Sheshet compares the bitter part to the donkey. -/
namespace Talmud.YouAndADonkeyAcquire
open Catalog

def paragraph2 : List String := ["דאיתמר", "קני", "כחמור", "לא", "קנה", "את", "וחמור", "רב", "נחמן", "אמר", "קנה", "מחצה", "ורב", "המנונא", "אמר", "לא", "אמר", "כלום", "ורב", "ששת", "אמר", "קנה", "הכל"]
def paragraph3 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "רבי", "יוסי", "אומר", "אין", "לך", "מר", "בקישות", "אלא", "פנימי", "שבו", "לפיכך", "כשהוא", "תורם", "מוסיף", "על", "החיצון", "שבו", "ותורם"]

def words : List String := paragraph2 ++ paragraph3
abbrev shareInHalves (p : Person) : Nat := if p = «rav-nachman-b-yaakov» then 1 else if p = «rav-sheshet» then 2 else 0
abbrev validTerumah (fromBitterPart addsFromOuter : Bool) := !fromBitterPart || addsFromOuter

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 4 = ["רב", "נחמן", "אמר", "קנה"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 3 = ["ורב", "ששת", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 4 = ["רבי", "יוסי", "אומר", "אין"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 16 = ["רב", "נחמן", "אמר", "קנה", "מחצה", "ורב", "המנונא", "אמר", "לא", "אמר", "כלום", "ורב", "ששת", "אמר", "קנה", "הכל"]) ∧
    (shareInHalves «rav-nachman-b-yaakov» = 1 ∧ shareInHalves «rav-sheshet» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 8 = ["לפיכך", "כשהוא", "תורם", "מוסיף", "על", "החיצון", "שבו", "ותורם"]) ∧
    (validTerumah true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YouAndADonkeyAcquire
