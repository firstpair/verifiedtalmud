import VerifiedTalmud.Catalog
/-! 84b:9–10. Since he could have claimed he bought it, and there were no witnesses to the seizure, he is believed. An ox handed over to a herdsman is different, so a claim of purchase is credible. -/
namespace Talmud.HerdsmanSeizesTheOrphansOx
open Catalog

def paragraph9 : List String := ["ההוא", "בקרא", "דיתמי", "דתפסי", "תורא", "מיניה", "בע\"ח", "אמר", "מחיים", "תפיסנא", "ליה", "ובקרא", "אמר", "לאחר", "מיתה", "תפסיה", "אתו", "לקמיה", "דרב", "נחמן", "אמר", "ליה", "אית", "לך", "סהדי", "דתפסיה", "אמר", "ליה", "לאו", "אמר", "ליה", "מגו", "דיכול", "למימר", "לקוח", "הוא", "בידי", "יכול", "נמי", "למימר", "מחיים", "תפיסנא", "ליה"]
def paragraph10 : List String := ["והאמר", "ר\"ל", "הגודרות", "אין", "להן", "חזקה", "שאני", "תורא", "דמסירה", "לרועה"]

def words : List String := paragraph9 ++ paragraph10
abbrev believedBySeizure (couldClaimBought witnessesToSeizure : Bool) := couldClaimBought && !witnessesToSeizure
abbrev couldClaimBought (livestock handedToHerdsman : Bool) := !livestock || handedToHerdsman

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 31).take 6 = ["מגו", "דיכול", "למימר", "לקוח", "הוא", "בידי"]) ∧
    (believedBySeizure true false = true ∧ believedBySeizure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 49).take 4 = ["שאני", "תורא", "דמסירה", "לרועה"]) ∧
    (couldClaimBought true true = true ∧ couldClaimBought true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerdsmanSeizesTheOrphansOx
