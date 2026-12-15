import VerifiedTalmud.Catalog
/-! 49a:19. Four ranks, scholars, scribes, beadles and ignoramuses, each becoming like the next: three descents. ר"א הגדול is Rabbi Eliezer the Great, Rabbi Eliezer ben Hyrcanus. From the day the Temple was destroyed; the flag marks a time after the destruction, when every rank above the lowest declines. -/
namespace Talmud.ScholarsBecameLikeScribes
open Catalog

def words : List String := ["ר\"א", "הגדול", "אומר", "מיום", "שחרב", "בית", "המקדש", "שרו", "חכימיא", "למהוי", "כספריא", "וספריא", "כחזניא", "וחזניא", "כעמא", "דארעא", "ועמא", "דארעא"]

abbrev descents (ranks : Nat) (afterDestruction : Bool) : Nat := if afterDestruction then ranks - 1 else 0
abbrev declining (afterDestruction : Bool) (rank : Nat) : Bool := afterDestruction && decide (0 < rank)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ר\"א", "הגדול"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 6 = ["שרו", "חכימיא", "למהוי", "כספריא", "וספריא", "כחזניא"]) ∧
    (n = 4 → descents n true = 3) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["מיום", "שחרב", "בית", "המקדש"]) ∧
    (declining d 2 = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ScholarsBecameLikeScribes
