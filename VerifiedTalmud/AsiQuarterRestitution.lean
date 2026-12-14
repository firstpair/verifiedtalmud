import VerifiedTalmud.Catalog
/-! 9a:14–17. Use one common valuation unit for land and money. Estate denotes the remaining property. Compare Rav Asi’s two quarters with equal components totaling a half. Keep valuations integral and forbid rounding. An equal allocation exists precisely when four divides the value of the remainder. -/
namespace Talmud.AsiQuarterRestitution
open Catalog

def paragraph14 : List String := ["והא", "אמרה", "רב", "אסי", "חדא", "זימנא", "דאיתמר", "האחים", "שחלקו", "ובא", "בעל", "חוב", "ונטל", "חלקו", "של", "אחד", "מהן", "רב", "אמר", "בטלה", "מחלוקת", "ושמואל", "אמר", "ויתר", "ורב", "אסי", "אמר", "נוטל", "רביע", "בקרקע", "ורביע", "במעות"]
def paragraph15 : List String := ["רב", "אמר", "בטלה", "מחלוקת", "קסבר", "האחים", "שחלקו", "כיורשים", "הוו"]
def paragraph16 : List String := ["ושמואל", "אמר", "ויתר", "קסבר", "האחים", "שחלקו", "לקוחות", "וכלוקח", "שלא", "באחריות", "דמי"]
def paragraph17 : List String := ["ורב", "אסי", "אמר", "נוטל", "רביע", "בקרקע", "ורביע", "במעות", "מספקא", "ליה", "אי", "כיורשין", "דמו", "אי", "כלקוחות", "דמו", "הלכך", "נוטל", "רביע", "בקרקע", "ורביע", "במעות"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def quarters (estate land money : Nat) := 4*land = estate ∧ 4*money = estate

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 3).take 1 = ["אסי"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s a b : Nat) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 5 = ["נוטל", "רביע", "בקרקע", "ורביע", "במעות"] ∧
     (words.drop 60).take 8 = ["מספקא", "ליה", "אי", "כיורשין", "דמו", "אי", "כלקוחות", "דמו"]) ∧
    (quarters s a b ↔ a = b ∧ 2*(a+b) = s) := by
  refine ⟨by decide, ?_⟩
  unfold quarters
  omega

theorem consequence (s : Nat) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 68).take 6 = ["הלכך", "נוטל", "רביע", "בקרקע", "ורביע", "במעות"]) ∧
    ((∃ a b, quarters s a b) ↔ s % 4 = 0) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,h,_⟩
    omega
  · intro h
    exact ⟨s / 4, s / 4, by unfold quarters; omega⟩

end Talmud.AsiQuarterRestitution
