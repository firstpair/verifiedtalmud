import VerifiedTalmud.Catalog
/-! 81b:18. Model the two reported rulings on the thanksgiving loaves, with ordinary wheat as a permitted control. Only wheat purchased with second-tithe money distinguishes Rabbi Yirmeya from Rabbi Zeira. The pair of answers identifies which of the three sources is being tested. Neither answer alone can do so across all three. -/
namespace Talmud.YirmeyaAndWheatBoughtWithTitheMoney
open Catalog

def words : List String := ["יתיב", "רבי", "ירמיה", "קמיה", "דרבי", "זירא", "ויתיב", "וקאמר", "לא", "שנו", "אלא", "מחיטי", "מעשר", "שני", "אבל", "מחיטין", "הלקוחות", "במעות", "מעשר", "שני", "יביא", "אמר", "ליה", "רבי", "אתה", "אומר", "כן", "אני", "אומר", "אפילו", "מחיטין", "הלקוחות", "במעות", "מעשר", "שני", "לא", "יביא", "ואימא", "טעמא", "דידי", "ואימא", "טעמא", "דידך", "אימא", "טעמא", "דידך", "תודה", "מהיכא", "קא", "ילפת", "לה", "משלמים"]

inductive Wheat where
 | tithe | bought | ordinary
 deriving DecidableEq
def permits (teacher : Person) (w : Wheat) := w == .ordinary || (decide (teacher = «rabbi-yirmeyah») && w == .bought)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["דרבי", "זירא"]) else
  false

theorem textualCase (w : Wheat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 6 = ["לא", "שנו", "אלא", "מחיטי", "מעשר", "שני"] ∧
     (words.drop 14).take 7 = ["אבל", "מחיטין", "הלקוחות", "במעות", "מעשר", "שני", "יביא"] ∧
     (words.drop 29).take 8 = ["אפילו", "מחיטין", "הלקוחות", "במעות", "מעשר", "שני", "לא", "יביא"]) ∧
    (permits «rabbi-yirmeyah» w ≠ permits «rav-zera» w ↔ w = .bought) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (x y : Wheat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 3 = ["מחיטי", "מעשר", "שני"] ∧
     (words.drop 15).take 5 = ["מחיטין", "הלקוחות", "במעות", "מעשר", "שני"] ∧
     (words.drop 37).take 6 = ["ואימא", "טעמא", "דידי", "ואימא", "טעמא", "דידך"]) ∧
    (((permits «rabbi-yirmeyah» x, permits «rav-zera» x) = (permits «rabbi-yirmeyah» y, permits «rav-zera» y) ↔ x = y) ∧ permits «rabbi-yirmeyah» .bought = permits «rabbi-yirmeyah» .ordinary ∧ permits «rav-zera» .bought = permits «rav-zera» .tithe) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.YirmeyaAndWheatBoughtWithTitheMoney
