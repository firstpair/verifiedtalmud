import VerifiedTalmud.Catalog
/-! 172b:1. The exilarch is a title here, not an identification with a particular holder of that office. -/
namespace Talmud.OpenAddressee
open Catalog

def words : List String := ["אמר", "רב", "הונא", "ממך", "אפילו", "מריש", "גלותא", "ואפילו", "משבור", "מלכא"]

inductive Candidate where | exilarch | ruler (p : Person) deriving DecidableEq
def examples (speaker : Person) : List Candidate :=
  if speaker = «rav-huna» then [.exilarch,.ruler «king-shapur»] else []
theorem witness : words.drop 5 = ["מריש","גלותא","ואפילו","משבור","מלכא"] ∧
    .ruler «king-shapur» ∈ examples «rav-huna» ∧ .exilarch ∈ examples «rav-huna» := by decide
theorem notUnique : ¬ ∃ x, ∀ y ∈ examples «rav-huna», y = x := by
  rintro ⟨x,h⟩
  have a := h (.ruler «king-shapur») witness.2.1
  have b := h .exilarch witness.2.2
  cases a.trans b.symm
theorem excludeTitle (c : Candidate) (h : c ∈ examples «rav-huna») (k : c ≠ .exilarch) :
    c = .ruler «king-shapur» := by simp [examples] at h; exact h.resolve_left k

end Talmud.OpenAddressee
