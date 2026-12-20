import VerifiedTalmud.Catalog
/-! 80b:8. Assume sale at the stated value without fees. Cash and the proceeds from already detached produce both buy land. Moving value between those sources leaves the principal unchanged. The yavam receives later yield. Compare Rabbi Meir’s attached-produce appraisal. If the value added to the bare land equals the detached proceeds, investing that increment creates the same principal under both methods. -/
namespace Talmud.LandFromMoneyOrDetachedProduce
open Catalog

def words : List String := ["הניח", "אחיו", "מעות", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "פירות", "התלושין", "מן", "הקרקע", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]
def context80bp9 : List String := ["המחוברין", "בקרקע", "אמר", "ר\"מ", "שמין", "אותן", "כמה", "הן", "יפין", "בפירות", "וכמה", "הן", "יפין", "בלא", "פירות", "והמותר", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]


def principal (money detached : Nat) := money + detached
def newLand (bare laden : Nat) := laden - bare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context80bp9.drop 2).take 2 = ["אמר", "ר\"מ"]) else
  false

theorem conversion (m d x : Nat) :
    ((words.drop 0).take 9 = ["הניח", "אחיו", "מעות", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"] ∧
     (words.drop 9).take 10 = ["פירות", "התלושין", "מן", "הקרקע", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]) ∧
    (x ≤ d → principal (m+x) (d-x) = principal m d) := by
  refine ⟨by decide, ?_⟩
  unfold principal
  omega

theorem notYield (b d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (context80bp9.drop 6).take 9 = ["כמה", "הן", "יפין", "בפירות", "וכמה", "הן", "יפין", "בלא", "פירות"] ∧
     (words.drop 9).take 4 = ["פירות", "התלושין", "מן", "הקרקע"]) ∧
    (newLand b (b+d) = principal 0 d ∧ b + newLand b (b+d) = b+d) := by
  refine ⟨by decide, ?_⟩
  unfold newLand principal
  omega

end Talmud.LandFromMoneyOrDetachedProduce
