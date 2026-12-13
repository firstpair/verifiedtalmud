import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Sotah 1:4:4. Formalize the alignment of two episodes with the recipients of Moses’ consecutive blessings. This does not adjudicate the episodes. -/
namespace Talmud.AdjacentBlessings
open Catalog

def episodes : List String := ["מַעֲשֶׂה", "רְאוּבֵן", "בְּבִלְהָה.", "וּמַעֲשֶׂה", "יְהוּדָה", "בְתָמָר."]
def blessing : List String := ["מֹשֶׁה", "לְבָרְכָן.", "יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת.", "וְזֹאת", "לִיהוּדָה."]

def episode (a b : Person) := a = «reuben» ∧ b = «bilhah» ∨ a = «judah» ∧ b = «tamar»
def consecutive (speaker a b : Person) := speaker = «moses» ∧ a = «reuben» ∧ b = «judah»
theorem identify (a b x y : Person) (h : consecutive «moses» a b) (p : episode a x) (q : episode b y) :
    x = «bilhah» ∧ y = «tamar» := by
  have ne : «reuben» ≠ «judah» := by decide
  unfold consecutive at h
  unfold episode at p q
  grind
theorem recover (p q : Person) :
    episode p «bilhah» ∧ episode q «tamar» ↔ consecutive «moses» p q := by
  simp [episode,consecutive,show «bilhah» ≠ «tamar» by decide,show «tamar» ≠ «bilhah» by decide]
theorem noSwap (x : Person) : ¬ (episode «reuben» x ∧ episode «judah» x) := by
  have ne : «reuben» ≠ «judah» ∧ «bilhah» ≠ «tamar» := by decide
  unfold episode
  grind

end Talmud.AdjacentBlessings
