import VerifiedTalmud.Catalog
/-! 65b:9–10. The flags mark that the first act has taken place and that their ruling is followed. Rabbi Yehuda HaNasi gave her four nights within twelve months, more than the single act after which Rav and Shmuel require separation. -/
namespace Talmud.SeparatingAfterTheFirstAct
open Catalog

def paragraph9 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "הלכה", "בועל", "בעילת", "מצוה", "ופורש"]
def paragraph10 : List String := ["מתיב", "רב", "חסדא", "מעשה", "ונתן", "לה", "רבי", "ד'", "לילות", "מתוך", "י\"ב", "חדש"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustSeparate (consummated rulingOfRavAndShmuel : Bool) := consummated && rulingOfRavAndShmuel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["ושמואל", "דאמרי"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 3 = ["מתיב", "רב", "חסדא"]) else
  if p = «rabi» then decide ((words.drop 13).take 3 = ["ונתן", "לה", "רבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["הלכה", "בועל", "בעילת", "מצוה", "ופורש"]) ∧
    (mustSeparate c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n m : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["מעשה", "ונתן", "לה", "רבי"]) ∧
    (n = 4 → m = 12 → 1 < n ∧ n < m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeparatingAfterTheFirstAct
