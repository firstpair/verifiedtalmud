import VerifiedTalmud.Catalog
/-! 118a:6–7. The first input measures the pain of childbirth, the second the multiplier; the passage gives twice, from etzev against itzavon. Code 1 stands for an angel, code 2 for God. Redemption is ascribed to an angel, sustenance to God as shepherd, so sustenance is harder. -/
namespace Talmud.SustenanceHarderThanBirthAndRedemption
open Catalog

def paragraph6 : List String := ["א\"ר", "יוחנן", "קשין", "מזונותיו", "של", "אדם", "כפליים", "כיולדה", "דאילו", "ביולדה", "כתי'", "(בראשית", "ג,", "טז)", "בעצב", "ובמזונות", "כתי'", "(בראשית", "ג,", "יז)", "בעצבון"]
def paragraph7 : List String := ["(א\"ר)", "יוחנן", "קשין", "מזונותיו", "של", "אדם", "יותר", "מן", "הגאולה", "דאילו", "בגאולה", "כתיב", "(בראשית", "מח,", "טז)", "המלאך", "הגואל", "אותי", "מכל", "רע", "מלאך", "בעלמא", "ואילו", "במזונות", "כתיב", "(בראשית", "מח,", "טו)", "האלהים", "הרועה", "אותי"]

def words : List String := paragraph6 ++ paragraph7
abbrev sustenanceHardness (birthPain factor : Nat) : Nat := birthPain * factor
abbrev agentFor (redemption sustenance : Bool) : Nat := if sustenance then 2 else if redemption then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["קשין", "מזונותיו", "של", "אדם", "כפליים", "כיולדה"]) ∧
    (sustenanceHardness b 2 = b + b) := by
  refine ⟨by decide, ?_⟩
  unfold sustenanceHardness
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 4 = ["מלאך", "בעלמא", "ואילו", "במזונות"]) ∧
    (agentFor true false = 1 ∧ agentFor false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SustenanceHarderThanBirthAndRedemption
