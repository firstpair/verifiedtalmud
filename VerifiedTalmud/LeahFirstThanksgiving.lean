import VerifiedTalmud.Catalog
/-! 7b:5. Rabbi Yoḥanan reports Rabbi Shimon ben Yoḥai’s claim. If Leah’s thanksgiving is first in the stated sense, any other instance must be at least as late. The universal negative before Leah fixes a unique first time in the model. It does not by itself distinguish simultaneous speakers. -/
namespace Talmud.LeahFirstThanksgiving
open Catalog

def words : List String := ["ואמר", "ר\"י", "משום", "ר\"ש", "בן", "יוחי", "מיום", "שברא", "הקב\"ה", "את", "עולמו", "לא", "היה", "אדם", "שהודה", "להקב\"ה", "עד", "שבאתה", "לאה", "והודתו", "שנאמר", "(בראשית", "כט,", "לה)", "הפעם", "אודה", "את", "ה':"]

def earliest (thanks : Nat → Prop) (t : Nat) := thanks t ∧ ∀ u, u < t → ¬thanks u

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["ר\"י"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["ר\"ש", "בן", "יוחי"]) else
  if p = «leah» then decide ((words.drop 18).take 1 = ["לאה"]) else
  false

theorem textualCase (thanks : Nat → Prop) (t u : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «leah» = true ∧
     (words.drop 16).take 4 = ["עד", "שבאתה", "לאה", "והודתו"] ∧
     (words.drop 24).take 4 = ["הפעם", "אודה", "את", "ה':"]) ∧
    (earliest thanks t → thanks u → t ≤ u) := by
  refine ⟨by decide, ?_⟩
  intro h hu
  exact Nat.le_of_not_gt (fun g => h.2 u g hu)

theorem consequence (thanks : Nat → Prop) (t u : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «leah» = true ∧
     (words.drop 6).take 10 = ["מיום", "שברא", "הקב\"ה", "את", "עולמו", "לא", "היה", "אדם", "שהודה", "להקב\"ה"]) ∧
    (earliest thanks t → earliest thanks u → t = u) := by
  refine ⟨by decide, ?_⟩
  intro h g
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => h.2 u l g.1)) (Nat.le_of_not_gt (fun l => g.2 t l h.1))

end Talmud.LeahFirstThanksgiving
