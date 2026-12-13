import VerifiedTalmud.Catalog
/-! 16a:8. The question about Rabbi Yehuda’s permission distinguishes temporary incapacity from permanent unfitness. For an animal unable to work now, failure of permanent unfitness is equivalent to fitness on some strictly later day. For every proposed waiting period there is a possible schedule of fitness that matches the injured animal throughout that period and then changes. This illustrates the dilemma without ruling on the sale. -/
namespace Talmud.YehudaAndTheFattenedOx
open Catalog

def words : List String := ["תיבעי", "לרבי", "יהודה", "עד", "כאן", "לא", "קא", "שרי", "רבי", "יהודה", "אלא", "בשבורה", "דלא", "אתי", "לכלל", "מלאכה", "אבל", "האי", "דכי", "משהי", "ליה", "אתי", "לכלל", "מלאכה", "אסור"]

def permanentlyUnfit (fit : Nat → Prop) := ∀ day, ¬ fit day
def eventual (fit : Nat → Prop) := ∃ day, 0 < day ∧ fit day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (fit : Nat → Prop) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["אלא", "בשבורה", "דלא", "אתי", "לכלל", "מלאכה"] ∧
     (words.drop 18).take 6 = ["דכי", "משהי", "ליה", "אתי", "לכלל", "מלאכה"]) ∧
    (¬ fit 0 → (¬ permanentlyUnfit fit ↔ eventual fit)) := by
  refine ⟨by decide, ?_⟩
  classical
  intro h
  unfold permanentlyUnfit eventual
  constructor
  · intro hn
    apply Classical.byContradiction
    intro he
    apply hn
    intro d hd
    exact he ⟨d, Nat.pos_of_ne_zero (by rintro rfl; contradiction), hd⟩
  · rintro ⟨d,_,hd⟩ hall; exact hall d hd

theorem consequence (period : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 9 = ["אבל", "האי", "דכי", "משהי", "ליה", "אתי", "לכלל", "מלאכה", "אסור"]) ∧
    (∃ fit : Nat → Prop, (∀ d, d ≤ period → ¬ fit d) ∧ eventual fit) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun d => period < d, fun _ h => Nat.not_lt.mpr h, period+1,Nat.succ_pos _,Nat.lt_succ_self _⟩

end Talmud.YehudaAndTheFattenedOx
