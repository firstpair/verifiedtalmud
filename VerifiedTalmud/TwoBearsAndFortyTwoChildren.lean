import VerifiedTalmud.Catalog
/-! 46b:24. The verse counts two she-bears; with forty-two children torn, each bear accounts for twenty-one. Forty and two. -/
namespace Talmud.TwoBearsAndFortyTwoChildren
open Catalog

def words : List String := ["(מלכים", "ב", "ב,", "כד)", "ותצאנה", "שתים", "דובים", "מן", "היער", "ותבקענה", "מהם", "ארבעים", "ושני", "ילדים"]

abbrev perBear (children bears : Nat) : Nat := children / bears

theorem textualCase (bears children : Nat) :
    ((words.drop 4).take 5 = ["ותצאנה", "שתים", "דובים", "מן", "היער"]) ∧
    (bears = 2 → children = 42 → perBear children bears = 21) := by
  refine ⟨by decide, ?_⟩
  unfold perBear
  intro hb hc
  subst hb hc
  decide

theorem consequence (forty two : Nat) :
    ((words.drop 11).take 3 = ["ארבעים", "ושני", "ילדים"]) ∧
    (forty = 40 → two = 2 → forty + two = 42) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoBearsAndFortyTwoChildren
