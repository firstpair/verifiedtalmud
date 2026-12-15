import VerifiedTalmud.Catalog
/-! 20b:1–2. The flags are: he kindled, he extinguished, and kindling divides the labors. The first tanna follows Rabbi Yose, for whom kindling was singled out only as a prohibition, so one act brings one sin offering. He follows Rabbi Natan: kindling was singled out to divide the labors, so the act counts as two labors and brings two offerings. Rabbi Eliezer son of Rabbi Tzadok is left unnamed: the catalog has only the two identical Elazar ben Tzadok entries. -/
namespace Talmud.KindlingSingledOutOrDividing
open Catalog

def paragraph1 : List String := ["כגון", "שנתכוין", "לכבות", "ולהבעיר", "דתנא", "קמא", "סבר", "לה", "כר'", "יוסי", "דאמר", "הבערה", "ללאו", "יצאת"]
def paragraph2 : List String := ["ור'", "אליעזר", "ברבי", "צדוק", "סבר", "לה", "כרבי", "נתן", "דאמר", "הבערה", "לחלק", "יצאת"]

def words : List String := paragraph1 ++ paragraph2
abbrev offerings (kindled extinguished divide : Bool) : Nat := if divide then (if kindled then 1 else 0) + (if extinguished then 1 else 0) else (if kindled || extinguished then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["כר'", "יוסי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 20).take 2 = ["כרבי", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 11).take 3 = ["הבערה", "ללאו", "יצאת"]) ∧
    (offerings true true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 12 = ["ור'", "אליעזר", "ברבי", "צדוק", "סבר", "לה", "כרבי", "נתן", "דאמר", "הבערה", "לחלק", "יצאת"]) ∧
    (offerings true true true = 2 ∧ offerings true false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindlingSingledOutOrDividing
