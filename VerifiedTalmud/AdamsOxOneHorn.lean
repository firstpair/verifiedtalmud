import VerifiedTalmud.Catalog
/-! 60a:7–8. Rav Naḥman notes that the word is written without the second yod, which supports one horn. Number the horns and the hooves by their order in the verse. -/
namespace Talmud.AdamsOxOneHorn
open Catalog

def paragraph7 : List String := ["ואמר", "רב", "יהודה", "שור", "שהקריב", "אדם", "הראשון", "קרן", "אחת", "היתה", "לו", "במצחו", "שנאמר", "(תהלים", "סט,", "לב)", "ותיטב", "לה'", "משור", "פר", "מקרין", "מפריס", "מקרין", "תרתי", "משמע", "אמר", "רב", "נחמן", "מקרן", "כתיב"]
def paragraph8 : List String := ["ואמר", "רב", "יהודה", "שור", "שהקריב", "אדם", "הראשון", "קרניו", "קודמות", "לפרסותיו", "שנאמר", "ותיטב", "לה'", "משור", "פר", "מקרין", "מפריס", "מקרין", "ברישא", "והדר", "מפריס"]

def words : List String := paragraph7 ++ paragraph8
abbrev horns (fullSpelling : Bool) : Nat := if fullSpelling then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «adam» then decide ((words.drop 5).take 2 = ["אדם", "הראשון"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 5 = ["קרן", "אחת", "היתה", "לו", "במצחו"]) ∧
    (horns false = 1 ∧ horns true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h f : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 3 = ["קרניו", "קודמות", "לפרסותיו"]) ∧
    (h = 1 → f = 2 → h < f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AdamsOxOneHorn
