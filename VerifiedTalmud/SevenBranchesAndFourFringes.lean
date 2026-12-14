import VerifiedTalmud.Catalog
/-! 28a:6–7. The numbers are the branches present and the seven required. The absence of any one prevents the mitzva. The first flag selects Rabbi Yishmael’s view, the second says some fringes are missing. For him each fringe is its own mitzva, so the remaining ones count; for the first tanna the four are one mitzva. -/
namespace Talmud.SevenBranchesAndFourFringes
open Catalog

def paragraph6 : List String := ["מתני׳", "שבעה", "קני", "מנורה", "מעכבין", "זה", "את", "זה", "שבעה", "נרותיה", "מעכבין", "זה", "את", "זה", "שתי", "פרשיות", "שבמזוזה", "מעכבות", "זו", "את", "זו", "אפילו", "כתב", "אחד", "מעכבן"]
def paragraph7 : List String := ["ד'", "פרשיות", "שבתפילין", "מעכבין", "זו", "את", "זו", "אפילו", "כתב", "אחד", "מעכבן", "ד'", "ציציות", "מעכבות", "זו", "את", "זו", "שארבעתן", "מצוה", "אחת", "רבי", "ישמעאל", "אומר", "ארבעתן", "ארבע", "מצות:"]

def words : List String := paragraph6 ++ paragraph7
abbrev complete (present required : Nat) : Prop := present = required
abbrev partialFulfilment (ishmaelView someMissing : Bool) := ishmaelView && someMissing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 45).take 4 = ["רבי", "ישמעאל", "אומר", "ארבעתן"]) else
  false

theorem textualCase (p r : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 7 = ["שבעה", "קני", "מנורה", "מעכבין", "זה", "את", "זה"]) ∧
    (r = 7 → p = 6 → ¬ complete p r) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  omega

theorem consequence (i : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 45).take 5 = ["רבי", "ישמעאל", "אומר", "ארבעתן", "ארבע"]) ∧
    (partialFulfilment i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SevenBranchesAndFourFringes
