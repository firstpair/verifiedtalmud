import VerifiedTalmud.Catalog
/-! 10:12:2. Restrict to the four named impediments without asserting overall sacrificial validity. -/
namespace Talmud.FourServiceNeeds
open Catalog

def wording : List String := ["הַכֹּהֲנִים", "וְהַלְּוִיִּם", "וְיִשְׂרָאֵל", "וּכְלֵי", "שִׁיר", "מְעַכְּבִין", "אֶת", "הַקָּרְבָּן."]

inductive Need where | priests | levites | israel | instruments deriving DecidableEq
def needs (p : Person) : List Need :=
  if p = «rabbi-shimon-b-elazar» then [.priests,.levites,.israel,.instruments] else []
def clearOf (p : Person) (ready : Need → Prop) := ∀ x ∈ needs p, ready x
theorem every (r : Need → Prop) : clearOf «rabbi-shimon-b-elazar» r ↔ ∀ x, r x := by
  constructor
  · intro h x; apply h; cases x <;> decide
  · exact fun h x _ => h x
theorem independent (n : Need) : ¬ clearOf «rabbi-shimon-b-elazar» (fun x => x ≠ n) := by
  rw [every]; exact fun h => h n rfl
theorem four : wording.take 5 = ["הַכֹּהֲנִים","וְהַלְּוִיִּם","וְיִשְׂרָאֵל","וּכְלֵי","שִׁיר"] ∧
    (needs «rabbi-shimon-b-elazar»).length = 4 := by decide

end Talmud.FourServiceNeeds
