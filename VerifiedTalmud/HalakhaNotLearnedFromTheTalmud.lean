import VerifiedTalmud.Catalog
/-! 7b:18–19. Shmuel said the halakha follows Rabbi Eliezer in four cases, yet a ruling for him is already taught in each. The first flag marks a ruling already taught in the mishna, the second Shmuel’s statement; a statement adds something only where nothing was taught. ר״א is Rabbi Eliezer, as in 7b:1 and the English. A final halakha is not learned from a statement in a mishna or baraita alone. The first flag marks an explicit ruling by an authority, the second a ruling that rests only on study of the text. -/
namespace Talmud.HalakhaNotLearnedFromTheTalmud
open Catalog

def paragraph18 : List String := ["מאי", "קמ\"ל", "שמואל", "בכולהו", "תנן", "הלכתא"]
def paragraph19 : List String := ["וכי", "תימא", "אחורי", "כלים", "קמ\"ל", "דלא", "תנן", "ולימא", "הלכה", "כר\"א", "באחורי", "כלים", "אלא", "הא", "קמ\"ל", "שאין", "למדין", "הלכה", "מפי", "תלמוד"]

def words : List String := paragraph18 ++ paragraph19
abbrev novelty (taughtInMishna statedRule : Bool) := statedRule && !taughtInMishna
abbrev mayRule (explicit studyOnly : Bool) := explicit || !studyOnly

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["מאי", "קמ\"ל", "שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 3 = ["ולימא", "הלכה", "כר\"א"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 3 = ["בכולהו", "תנן", "הלכתא"]) ∧
    (novelty true r = false ∧ (novelty t r = true ↔ t = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (e s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 5 = ["שאין", "למדין", "הלכה", "מפי", "תלמוד"]) ∧
    (mayRule e s = false ↔ e = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.HalakhaNotLearnedFromTheTalmud
