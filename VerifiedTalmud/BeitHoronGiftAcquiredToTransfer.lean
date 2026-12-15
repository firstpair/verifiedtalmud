import VerifiedTalmud.Catalog
/-! 48b:5–6. The flags mark that we follow Rav Naḥman, for whom acquiring in order to transfer is acquiring, and that the wedding meal proves the gift was not meant. In the Beit Ḥoron case the gift did not take effect; Rav Naḥman answered once that the meal proved it. The flags mark that we follow Rabbi Eliezer and that the benefit is mere forbearance. The mishna is Rabbi Eliezer’s, who forbids even forbearance to one under a vow not to benefit. This is the Tanna Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.BeitHoronGiftAcquiredToTransfer
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "והא", "מתנת", "בית", "חורון", "דקני", "על", "מנת", "להקנות", "הוא", "ולא", "קא", "קני"]
def paragraph6 : List String := ["זימנין", "אמר", "ליה", "משום", "דסעודתו", "מוכחת", "עליו", "וזימנין", "אמר", "ליה", "ר'", "אליעזר", "היא", "דאמר", "אפילו", "ויתור", "אסור", "במודר", "הנאה"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquires (nahmanView mealProves : Bool) : Bool := nahmanView && !mealProves
abbrev forbiddenBenefit (eliezerView waiver : Bool) : Bool := waiver && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (n m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 12 = ["והא", "מתנת", "בית", "חורון", "דקני", "על", "מנת", "להקנות", "הוא", "ולא", "קא", "קני"]) ∧
    (acquires n m = true ↔ n = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 5 = ["אפילו", "ויתור", "אסור", "במודר", "הנאה"]) ∧
    (forbiddenBenefit e w = true ↔ e = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.BeitHoronGiftAcquiredToTransfer
