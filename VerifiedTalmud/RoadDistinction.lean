import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:9:3. Joshua invokes voluntary hardship in Judah ben Pappos’s case. Zeira adds the condition that others are not put to shame.
MODEL: Compare the hardship argument and the praise objection for this traveler. Leave his actual office and effect on others open.
-/
namespace Talmud.RoadDistinction
open Catalog

def ground (actor v : Person) (scholar official shames : Prop) :=
  actor = «jehudah-b-pappos» ∧
  ((v = «rabban-gamliel» ∧ scholar ∧ ¬official) ∨
   (v = «rabbi-yehoshua-b-hananyah» ∧ ¬shames))

theorem hardshipOnly (s o h : Prop) :
    (ground «jehudah-b-pappos» «rabbi-yehoshua-b-hananyah» s o h ∧
      ¬ ground «jehudah-b-pappos» «rabban-gamliel» s o h) ↔
    ¬h ∧ (¬s ∨ o) := by
  simp [ground, «rabban-gamliel», «rabbi-yehoshua-b-hananyah»] <;> grind

theorem noCommon (s o h : Prop) :
    ¬(ground «jehudah-b-pappos» «rabbi-yehoshua-b-hananyah» s o h ∨
      ground «jehudah-b-pappos» «rabban-gamliel» s o h) ↔
    h ∧ (s → o) := by
  simp [ground, «rabban-gamliel», «rabbi-yehoshua-b-hananyah»] <;> grind

end Talmud.RoadDistinction
