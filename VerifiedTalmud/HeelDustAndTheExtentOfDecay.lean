import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:9–11. Read Natan son of Oshaya’s example with complete decay. Both answers agree when the heel is merely the route of exit. False for whole represents isolated limb decay. The final teiku leaves that case open. -/
namespace Talmud.HeelDustAndTheExtentOfDecay
open Catalog

def paragraph9 : List String := ["בעי", "ר'", "ירמיה", "רקב", "הבא", "מן", "העקב", "מהו", "כי", "גמרינן", "רקב", "הבא", "מכוליה", "מת", "אבל", "דאתי", "מן", "עקב", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph10 : List String := ["ת\"ש", "דתני", "ר'", "נתן", "ברבי", "אושעיא", "רקב", "הבא", "משני", "מתים", "טמא", "ואי", "ס\"ד", "הבא", "מן", "העקב", "לא", "זיל", "הכא", "דלמא", "דרך", "עקב", "קאתי", "והכא", "דלמא", "דרך", "עקב", "קאתי"]
def paragraph11 : List String := ["אי", "דאירקיב", "כוליה", "מת", "וקאתי", "דרך", "עקב", "הכי", "נמי", "אלא", "הכא", "כגון", "דאירקיב", "חד", "אבר", "וקאתי", "דרך", "עקב", "מאי", "תיקו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev participants := [«rabbi-yirmeyah»,«rav-natan-b-oshaya»]
abbrev impure (whole acceptLimb : Bool) := whole || acceptLimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  if p = «rav-natan-b-oshaya» then decide ((words.drop 25).take 4 = ["ר'", "נתן", "ברבי", "אושעיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 0).take 8 = ["בעי", "ר'", "ירמיה", "רקב", "הבא", "מן", "העקב", "מהו"] ∧
     (words.drop 25).take 9 = ["ר'", "נתן", "ברבי", "אושעיא", "רקב", "הבא", "משני", "מתים", "טמא"] ∧
     (words.drop 51).take 9 = ["אי", "דאירקיב", "כוליה", "מת", "וקאתי", "דרך", "עקב", "הכי", "נמי"]) ∧
    (participants.Nodup ∧ impure true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 60).take 11 = ["אלא", "הכא", "כגון", "דאירקיב", "חד", "אבר", "וקאתי", "דרך", "עקב", "מאי", "תיקו"]) ∧
    (impure w true ≠ impure w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HeelDustAndTheExtentOfDecay
