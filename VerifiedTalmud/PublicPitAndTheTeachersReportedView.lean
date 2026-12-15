import VerifiedTalmud.Catalog
/-! 30a:1–2. Use the aligned continuation to assign liability to the teaching transmitted in Yishmael’s name and exemption to the reporter personally. Fix the same pit throughout. Each voice has one ruling, so opposite results require distinct attributions. -/
namespace Talmud.PublicPitAndTheTeachersReportedView
open Catalog

def paragraph1 : List String := ["משום", "רבי", "ישמעאל", "כו'"]
def paragraph2 : List String := ["לא", "קשיא", "הא", "דידיה", "הא", "דרביה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev teacher := «rabbi-yishmael-b-elisha»
inductive Voice where | own | reported deriving DecidableEq
abbrev liable (v : Voice) := v == .reported

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (v : Voice) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["משום", "רבי", "ישמעאל"] ∧
     (words.drop 6).take 4 = ["הא", "דידיה", "הא", "דרביה:"]) ∧
    (teacher = «rabbi-yishmael-b-elisha» ∧ (liable v = true ↔ v = .reported)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v w : Voice) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 6 = ["לא", "קשיא", "הא", "דידיה", "הא", "דרביה:"]) ∧
    (liable v ≠ liable w ↔ v ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

end Talmud.PublicPitAndTheTeachersReportedView
