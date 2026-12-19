import VerifiedTalmud.Catalog
/-! 73a:2. Assume uncertainty about which upper surface received the pressed figs. Rabbi Meir reports Rabbi Eliezer treating the upper portions as separated. Count in equal units the additional mass available when the lower layers can join. Keep the same treatment of uncertain upper layers for the barrel and basket examples. When the tops fall short, the lower mass must cover at least that shortfall for any fixed threshold. -/
namespace Talmud.UpperLayersOfPressedFigs
open Catalog

def words : List String := ["דתניא", "ליטרא", "קציעות", "שדרסה", "על", "פי", "עיגול", "ואינו", "יודע", "באיזו", "עיגול", "דרסה", "על", "פי", "חבית", "ואינו", "יודע", "באיזו", "חבית", "דרסה", "על", "פי", "כוורת", "ואינו", "יודע", "באיזו", "כוורת", "דרסה"]

def context73ap3 : List String := ["ר\"מ", "אומר", "ר\"א", "אומר", "רואין", "את", "העליונות", "כאילו", "הן", "פרודות", "והתחתונות", "מעלות", "את", "העליונות"]
def eligibleMass (includeLower : Bool) (tops below : Nat) := tops + if includeLower then below else 0
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context73ap3.drop 0).take 2 = ["ר\"מ", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context73ap3.drop 2).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["ליטרא", "קציעות", "שדרסה", "על", "פי", "עיגול"] ∧
     (words.drop 7).take 5 = ["ואינו", "יודע", "באיזו", "עיגול", "דרסה"]) ∧
    (((context73ap3.drop 10).take 4 = ["והתחתונות", "מעלות", "את", "העליונות"]) ∧ (eligibleMass true a b - eligibleMass false a b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [eligibleMass]

theorem consequence (a b needed : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 3 = ["על", "פי", "חבית"] ∧
     (words.drop 20).take 3 = ["על", "פי", "כוורת"]) ∧
    (((context73ap3.drop 10).take 4 = ["והתחתונות", "מעלות", "את", "העליונות"]) ∧ (a < needed → (needed ≤ eligibleMass true a b ↔ needed - a ≤ b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [eligibleMass]
  omega

end Talmud.UpperLayersOfPressedFigs
