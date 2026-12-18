import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Shabbat 152a:9–10. Rav’s reply contrasts Barzillai at eighty
with the maidservant at ninety-two. Test a uniform threshold explanation
of these two reports, without endorsing a general claim about aging. -/
namespace Talmud.TasteThreshold
open Catalog

def fits (p : Person) (cutoff : Nat) := p = «barzilai-the-giladi» ∧ cutoff ≤ 80
def tastes (n cutoff : Nat) := n < cutoff
def attribution9 : List String := ["ואף", "ברזילי", "הגלעדי", "אמר", "לדוד", "(שמואל", "ב", "יט,", "לו)", "בן", "שמנים", "שנה", "אנכי", "היום", "האדע", "בין", "טוב", "לרע", "מכאן", "שדעותן", "של", "זקנים", "משתנות", "אם", "יטעם", "עבדך", "את", "אשר", "אוכל", "ואת", "אשר", "אשתה", "מכאן", "ששפתותיהן", "של", "זקנים", "מתרפטות", "אם", "אשמע", "עוד", "בקול", "שרים", "ושרות", "מכאן", "שאזניהם", "של", "זקנים", "מתכבדות"]
def attribution10 : List String := ["אמר", "רב", "ברזילי", "הגלעדי", "שקרא", "הוה", "דההיא", "אמתא", "דהויא", "בי", "רבי", "בת", "תשעין", "ותרתין", "שנין", "והות", "טעמא", "קידרא", "רבא", "אמר", "ברזילי", "הגלעדי", "שטוף", "בזמה", "הוה", "וכל", "השטוף", "בזמה", "זקנה", "קופצת", "עליו", "תניא", "רבי", "ישמעאל", "ברבי", "יוסי", "אומר", "תלמידי", "חכמים", "כל", "זמן", "שמזקינין", "חכמה", "נתוספת", "בהם", "שנאמר", "(איוב", "יב,", "יב)", "בישישים", "חכמה", "ואורך", "ימים", "תבונה", "ועמי", "הארץ", "כל", "זמן", "שמזקינין", "טפשות", "נתוספת", "בהן", "שנאמר", "(איוב", "יב,", "כ)", "מסיר", "שפה", "לנאמנים", "וטעם", "זקנים", "יקח"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution9.drop 4).take 1 = ["לדוד"]) else
  if p = «rav» then decide ((attribution10.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rava» then decide ((attribution10.drop 18).take 1 = ["רבא"]) else
  if p = «rabi» then decide ((attribution10.drop 9).take 2 = ["בי", "רבי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution10.drop 33).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  if p = «book-of-job» then decide ((attribution10.drop 46).take 3 = ["(איוב", "יב,", "יב)"]) else
  false

theorem counterexample (k : Nat) (h : fits «barzilai-the-giladi» k) : (participant «king-david» = true ∧
     participant «rav» = true ∧
     participant «rava» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «book-of-job» = true) ∧
    (¬tastes 92 k) := by
  refine ⟨by decide, ?_⟩
  unfold fits at h
  unfold tastes
  omega
theorem inconsistent : (participant «king-david» = true ∧
     participant «rav» = true ∧
     participant «rava» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «book-of-job» = true) ∧
    (¬∃ k, fits «barzilai-the-giladi» k ∧ tastes 92 k) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨k,h,g⟩
  exact (counterexample k h).2 g
theorem individual (n : Nat) :
    (participant «king-david» = true ∧
     participant «rav» = true ∧
     participant «rava» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «book-of-job» = true) ∧
    ((∃ k, fits «barzilai-the-giladi» k ∧ tastes 92 (k+n)) ↔ 13 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp only [fits,tastes]
  constructor
  · rintro ⟨k,h,g⟩
    omega
  · intro h
    exact ⟨80,⟨trivial,Nat.le_refl _⟩,by omega⟩

end Talmud.TasteThreshold
