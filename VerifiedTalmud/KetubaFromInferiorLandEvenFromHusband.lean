import VerifiedTalmud.Catalog
/-! 50a:4–5. The first flag marks collection from orphans, the second that the enactment’s own reason applies (a woman wants to marry more than a man does). Ravina argues that this reason covers collection from the husband too, so the rule is not limited to orphans, refuting Mar Zutra; the Mar Zutra refuted is taken to be Mar Zutra son of Rav Nahman, whose next ruling the Gemara cites. The first flag marks collection from orphans, the second that the note grants collection from the best land. Mar Zutra son of Rav Nahman, quoting Rav Nahman, rules that against orphans it collects only from inferior land even when it says “best”; collection from the borrower himself is modeled with the usual intermediate land unless the note says best. -/
namespace Talmud.KetubaFromInferiorLandEvenFromHusband
open Catalog

def paragraph4 : List String := ["אמר", "רבינא", "ת\"ש", "מעיקרא", "דתקנתין", "יותר", "ממה", "שהאיש", "רוצה", "לישא", "אשה", "רוצה", "לינשא", "ואי", "ס\"ד", "מיתמי", "האי", "משום", "דיתמי", "הוא", "תיובתא", "דמר", "זוטרא", "תיובתא:"]
def paragraph5 : List String := ["אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "משמיה", "דרב", "נחמן", "שט\"ח", "היוצא", "על", "היתומין", "אע\"פ", "שכתוב", "בו", "שבח", "אינו", "גובה", "אלא", "מן", "הזיבורית"]

def words : List String := paragraph4 ++ paragraph5
abbrev ketubaFromInferior (fromOrphans enactmentReason : Bool) := enactmentReason || fromOrphans
abbrev noteCollectsFrom (fromOrphans writtenBest : Bool) : String := if fromOrphans then "inferior" else if writtenBest then "best" else "intermediate"

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 25).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 3 = ["משמיה", "דרב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 8 = ["יותר", "ממה", "שהאיש", "רוצה", "לישא", "אשה", "רוצה", "לינשא"]) ∧
    (ketubaFromInferior false true = true ∧ ketubaFromInferior true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 33).take 13 = ["שט\"ח", "היוצא", "על", "היתומין", "אע\"פ", "שכתוב", "בו", "שבח", "אינו", "גובה", "אלא", "מן", "הזיבורית"]) ∧
    (noteCollectsFrom true b = "inferior" ∧ noteCollectsFrom false true = "best" ∧ noteCollectsFrom false false = "intermediate") := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KetubaFromInferiorLandEvenFromHusband
