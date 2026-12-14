import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:8–9. The flags mark Rabbi Eliezer’s general view that walking acquires and a path made for walking. Even without his view, a vineyard path is acquired by walking. The flags mark a vineyard path and partitions bounding it. With bounding partitions the path is wide enough to carry and turn with the load; otherwise it is only wide enough to lift and set down a foot. -/
namespace Talmud.VineyardPathAcquiredByWalking
open Catalog

def paragraph8 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "מודים", "חכמים", "לר\"א", "בשביל", "של", "כרמים", "הואיל", "ונעשה", "להילוך", "נקנה", "בהילוך"]
def paragraph9 : List String := ["כי", "אתו", "לקמיה", "דרב", "יצחק", "בר", "אמי", "אמר", "להו", "הבו", "ליה", "כי", "היכי", "דדרי", "טונא", "דשבישתא", "והדר", "ולא", "אמרן", "אלא", "דמסיימין", "מחיצתא", "אבל", "לא", "מסיימין", "מחיצתא", "כי", "היכי", "דשקיל", "כרעא", "ומנח", "כרעא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev byWalking (eliezerView madeForWalking : Bool) : Bool := eliezerView || madeForWalking
abbrev loadWidth (vineyardPath partitionsEnd : Bool) : Bool := vineyardPath && partitionsEnd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rav-yitzhak-b-ami» then decide ((words.drop 18).take 4 = ["דרב", "יצחק", "בר", "אמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 7).take 6 = ["בשביל", "של", "כרמים", "הואיל", "ונעשה", "להילוך"]) ∧
    (byWalking false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 32).take 5 = ["ולא", "אמרן", "אלא", "דמסיימין", "מחיצתא"]) ∧
    (loadWidth v p = true ↔ v = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.VineyardPathAcquiredByWalking
