import VerifiedTalmud.Catalog
/-! 5a:16–18. The flags mark that the defendant denied the whole claim and that Rav Naḥman’s ordinance applies. The mishna exempts him; the ordinance imposes the oath. The flags mark a partial admission and that the oath rests on an ordinance. A Torah oath comes from admission, not from the ordinance. -/
namespace Talmud.HesetOathIsAnOrdinance
open Catalog

def paragraph16 : List String := ["השתא", "נמי", "דליתא", "לדר'", "חייא", "נחייביה", "מדרב", "נחמן"]
def paragraph17 : List String := ["דתנן", "מנה", "לי", "בידך", "אין", "לך", "בידי", "פטור", "ואמר", "רב", "נחמן", "משביעין", "אותו", "שבועת", "היסת"]
def paragraph18 : List String := ["דרב", "נחמן", "תקנתא", "היא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev heset (deniesAll ordinance : Bool) : Bool := deniesAll && ordinance
abbrev torahOath (admitsPart byOrdinance : Bool) : Bool := admitsPart && !byOrdinance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 4 = ["חייא", "נחייביה", "מדרב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 4 = ["ואמר", "רב", "נחמן", "משביעין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 19).take 4 = ["משביעין", "אותו", "שבועת", "היסת"]) ∧
    (heset true true = true ∧ heset d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 4 = ["דרב", "נחמן", "תקנתא", "היא"]) ∧
    (torahOath true false = true ∧ torahOath a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HesetOathIsAnOrdinance
