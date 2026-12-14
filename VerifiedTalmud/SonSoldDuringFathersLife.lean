import VerifiedTalmud.Catalog
/-! 36b:3–5. The first flag marks that ownership of the produce counts as ownership of the property, the second that the son died before his father. Rabbi Yoḥanan holds it does, so the father’s ownership prevails and the buyer does not acquire. With the flags as above: Reish Lakish holds that ownership of produce is not ownership of the property, so the son’s sale stands. -/
namespace Talmud.SonSoldDuringFathersLife
open Catalog

def paragraph3 : List String := ["ואיתמר", "מכר", "הבן", "בחיי", "האב", "ומת", "הבן", "בחיי", "האב", "ר'", "יוחנן", "אמר", "לא", "קנה", "לוקח", "וריש", "לקיש", "אמר", "קנה", "לוקח"]
def paragraph4 : List String := ["ר'", "יוחנן", "אמר", "לא", "קנה", "לוקח", "קנין", "פירות", "כקנין", "הגוף", "דמי"]
def paragraph5 : List String := ["ור\"ל", "אמר", "קנה", "לוקח", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev buyerAcquires (fruitsLikeBody sonDiedFirst : Bool) := !(fruitsLikeBody && sonDiedFirst)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 4 = ["ר'", "יוחנן", "אמר", "לא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 3 = ["וריש", "לקיש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 5 = ["קנין", "פירות", "כקנין", "הגוף", "דמי"]) ∧
    (buyerAcquires true true = false ∧ buyerAcquires true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 6 = ["קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי:"]) ∧
    (buyerAcquires false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SonSoldDuringFathersLife
