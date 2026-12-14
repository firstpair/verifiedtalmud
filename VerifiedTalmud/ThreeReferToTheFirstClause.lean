import VerifiedTalmud.Catalog
/-! 43b:2. Count Shmuel, Rabbi Ḥiyya bar Rav and Rabbi Yoḥanan as one each. The definition lists the three named in the paragraph. -/
namespace Talmud.ThreeReferToTheFirstClause
open Catalog

def words : List String := ["אמר", "שמואל", "ארישא", "וכן", "אמר", "רבי", "חייא", "בר", "רב", "ארישא", "וכן", "א\"ר", "יוחנן", "ארישא"]

abbrev onFirstClause (p : Person) : Bool := decide (p = «shmuel-(amora)») || decide (p = «rav-hiyya-b-rav») || decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 6).take 3 = ["חייא", "בר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["יוחנן", "ארישא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "שמואל", "ארישא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["וכן", "אמר", "רבי", "חייא", "בר", "רב", "ארישא"]) ∧
    (onFirstClause «shmuel-(amora)» = true ∧ onFirstClause «rav-hiyya-b-rav» = true ∧ onFirstClause «rabbi-yochanan-b-napacha» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReferToTheFirstClause
