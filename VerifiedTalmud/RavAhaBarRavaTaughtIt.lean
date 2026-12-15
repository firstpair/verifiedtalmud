import VerifiedTalmud.Catalog
/-! 29a:14. The first flag marks a named teacher, the second that he recites it as a tannaitic teaching (תנא לה). Both hold. The Gemara had one formulation; Rav Aḥa bar Rava teaches it again, giving two. -/
namespace Talmud.RavAhaBarRavaTaughtIt
open Catalog

def words : List String := ["רב", "אחא", "בר", "רבא", "תנא", "לה"]

abbrev taughtAsBaraita (named recited : Bool) : Bool := named && recited
abbrev versions (n : Nat) : Nat := n + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 0).take 4 = ["רב", "אחא", "בר", "רבא"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 0).take 6 = ["רב", "אחא", "בר", "רבא", "תנא", "לה"]) ∧
    (taughtAsBaraita n r = true ↔ n = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (v : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 4).take 2 = ["תנא", "לה"]) ∧
    (v = 1 → versions v = 2) := by
  refine ⟨by decide, ?_⟩
  unfold versions
  omega

end Talmud.RavAhaBarRavaTaughtIt
