import VerifiedTalmud.Catalog
/-! 22a:14. Restrict the earlier category to the blood excluded in this reading. Susceptibility is distinct from actual impurity. The aligned commentary places the included category after death. Limit the domain to the two categories compared. -/
namespace Talmud.TheSchoolOfYishmaelOnSusceptibility
open Catalog

def words : List String := ["תנא", "דבי", "רבי", "ישמעאל", "(במדבר", "כג,", "כד)", "ודם", "חללים", "ישתה", "פרט", "לדם", "קילוח", "שאינו", "מכשיר", "את", "הזרעים"]

inductive Timing where | beforeDeath | afterDeath deriving DecidableEq
abbrev susceptible (otherConditions : Bool) (t : Timing) := otherConditions = true ∧ t = .afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 7 = ["פרט", "לדם", "קילוח", "שאינו", "מכשיר", "את", "הזרעים"]) ∧
    (¬ susceptible o .beforeDeath) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Timing) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 3 = ["ודם", "חללים", "ישתה"] ∧
     (words.drop 13).take 4 = ["שאינו", "מכשיר", "את", "הזרעים"]) ∧
    (susceptible true t ↔ t = .afterDeath) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheSchoolOfYishmaelOnSusceptibility
