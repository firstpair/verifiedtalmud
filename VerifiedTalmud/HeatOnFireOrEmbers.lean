import VerifiedTalmud.Catalog
/-! 49b:2–4. On fire. Embers. -/
namespace Talmud.HeatOnFireOrEmbers
open Catalog

def paragraph2 : List String := ["או", "שופתה", "על", "גבי", "האור", "אם", "האור", "מעמידה", "בידוע", "שמוציא", "משקה", "ואם", "לאו", "בידוע", "שמכניס", "משקה"]
def paragraph3 : List String := ["ר'", "יוסי", "אומר", "אף", "לא", "שופתה", "על", "גבי", "האור", "מפני", "שהאור", "מעמידה", "אלא", "שופתה", "על", "גבי", "הרמץ", "אם", "רמץ", "מעמידה", "בידוע", "שמוציא", "משקה", "ואם", "לאו", "בידוע", "שכונס", "משקה", "היה", "טורד", "טיפה", "אחר", "טיפה", "בידוע", "שכונס", "משקה"]
def paragraph4 : List String := ["מאי", "איכא", "בין", "ת\"ק", "לר'", "יהודה", "אמר", "עולא", "כינוס", "על", "ידי", "הדחק", "איכא", "בינייהו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fire5476 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["או", "שופתה", "על", "גבי", "האור"]) ∧
    (fire5476 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 5 = ["אלא", "שופתה", "על", "גבי", "הרמץ"]) ∧
    (fire5476 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeatOnFireOrEmbers
