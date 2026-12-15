import VerifiedTalmud.Catalog
/-! 39b:18. Read Helbo as the indexed sage. Kahana remains unnumbered. The assigned paragraph ends before the announced words. The second named participant goes out and announces. Keep both actions in their stated order. -/
namespace Talmud.TheIllnessAndTheAnnouncement
open Catalog

def words : List String := ["רב", "חלבו", "חלש", "נפק", "אכריז", "רב", "כהנא"]

inductive Event where | illness | departure | announcement deriving DecidableEq
abbrev events := [Event.illness,.departure,.announcement]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 0).take 2 = ["רב", "חלבו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 0).take 7 = ["רב", "חלבו", "חלש", "נפק", "אכריז", "רב", "כהנא"]) ∧
    (events[0]? = some .illness ∧ events[1]? = some .departure) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 3).take 4 = ["נפק", "אכריז", "רב", "כהנא"]) ∧
    (events.drop 1 = [.departure,.announcement]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheIllnessAndTheAnnouncement
