import VerifiedTalmud.Catalog
/-! 29b:1–2. The number counts years since the sale; the plural “years of crops” means at least two. The flags mark blight or mildew, the Sabbatical Year and leaving the field fallow: the first two do not count, a fallow year does. Rabbi Eliezer adds that a field sold full of produce before the New Year yields three crops in two years. -/
namespace Talmud.RedeemingAfterTwoCropYears
open Catalog

def paragraph1 : List String := ["מתני׳", "המוכר", "את", "שדהו", "בשעת", "היובל", "אינו", "מותר", "לגאול", "פחות", "משתי", "שנים", "שנאמר", "(ויקרא", "כה,", "טו)", "במספר", "שני", "תבואות", "ימכר", "לך"]
def paragraph2 : List String := ["היתה", "שנת", "שדפון", "וירקון", "או", "שנת", "שביעית", "אינו", "עולה", "מן", "המנין", "נרה", "או", "הובירה", "עולה", "לו", "מן", "המנין", "רבי", "אליעזר", "אומר", "מכרה", "לו", "לפני", "ראש", "השנה", "והיא", "מליאה", "פירות", "הרי", "זה", "אוכל", "ממנה", "שלש", "תבואות", "בשתי", "שנים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRedeem (years : Nat) : Bool := decide (2 ≤ years)
abbrev counted (blight sabbatical fallow : Bool) : Bool := !(blight || sabbatical)
abbrev crops (sage : Person) (fullOfFruit : Bool) : Nat := if sage = «rabbi-eliezer-b-hyrcanus» ∧ fullOfFruit = true then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 39).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 6 = ["אינו", "מותר", "לגאול", "פחות", "משתי", "שנים"]) ∧
    (mayRedeem n = true ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [mayRedeem]

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 54).take 3 = ["שלש", "תבואות", "בשתי"]) ∧
    (counted false false true = true ∧ counted true false false = false ∧ counted false true false = false ∧ crops «rabbi-eliezer-b-hyrcanus» true = 3 ∧ crops «rabbi-eliezer-b-hyrcanus» false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemingAfterTwoCropYears
