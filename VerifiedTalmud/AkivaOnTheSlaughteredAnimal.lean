import VerifiedTalmud.Catalog
/-! 28a:10. Once one of the bloods has been sprinkled for her, the husband can no longer nullify her naziriteship, on every view. The flag marks a slaughtered animal. Rabbi Akiva (ר״ע) says that even once one of her animals has been slaughtered he cannot nullify; the first tanna, not a catalog person, is modeled by the other branch. -/
namespace Talmud.AkivaOnTheSlaughteredAnimal
open Catalog

def words : List String := ["מתני׳", "נזרק", "עליה", "אחד", "מן", "הדמים", "אינו", "יכול", "להפר", "ר\"ע", "אומר", "אפילו", "נשחטה", "עליה", "אחת", "מכל", "הבהמות", "אינו", "יכול", "להפר"]

abbrev canNullify (p : Person) (sprinkled slaughtered : Bool) : Bool := if p = «rabbi-akiva» then !sprinkled && !slaughtered else !sprinkled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["נזרק", "עליה", "אחד", "מן", "הדמים", "אינו", "יכול", "להפר"]) ∧
    (canNullify «rabbi-akiva» true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 9 = ["אפילו", "נשחטה", "עליה", "אחת", "מכל", "הבהמות", "אינו", "יכול", "להפר"]) ∧
    (canNullify «rabbi-akiva» false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaOnTheSlaughteredAnimal
