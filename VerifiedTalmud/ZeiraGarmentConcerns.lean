import VerifiedTalmud.Catalog
/-! 40b:2–4. Count the name across Rava’s report and the later line, regardless of the title preceding it. Use the tearing clause and the night garment as markers. Only one occurrence precedes the tearing clause. -/
namespace Talmud.ZeiraGarmentConcerns
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רבא", "הא", "מילתא", "אמרי", "ואיתמר", "במערבא", "משום", "דרבי", "זירא", "כוותי", "שמא", "יקרע", "סדינו", "בתוך", "ג'", "ויתפרנו"]
def paragraph3 : List String := ["והתורה", "אמרה", "תעשה", "ולא", "מן", "העשוי"]
def paragraph4 : List String := ["שרא", "רבי", "זירא", "לסדיניה", "רב", "זירא", "אמר", "גזירה", "נמי", "משום", "כסות", "לילה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 6 = ["ואיתמר", "במערבא", "משום", "דרבי", "זירא", "כוותי"] ∧
     (words.drop 28).take 8 = ["רב", "זירא", "אמר", "גזירה", "נמי", "משום", "כסות", "לילה"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 3 = ["שמא", "יקרע", "סדינו"] ∧
     (words.drop 33).take 3 = ["משום", "כסות", "לילה"]) ∧
    ((hits.filter (· < 12)).length = 1 ∧ hits.reverse.headD 0 < 34) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraGarmentConcerns
