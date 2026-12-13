import VerifiedTalmud.Catalog
/-! 16b:5–6. Treat visibility separately from mere presence. Track the additional requirement attributed to Yishmael. -/
namespace Talmud.VisibleElements
open Catalog

def words : List String := ["עפר", "סוטה", "ואפר", "פרה", "ורוק", "יבמה", "משום", "רבי", "ישמעאל", "אמרו", "אף", "דם", "צפור"]

inductive Element where | dust | ash | saliva | blood deriving DecidableEq
def common : List Element := [.dust,.ash,.saliva]
def needed (p : Person) := if p = «rabbi-yishmael-b-elisha» then common ++ [.blood] else common
def visible (l : List Element) (v : Element → Prop) := ∀ e ∈ l, v e
theorem extra (v : Element → Prop) :
    visible (needed «rabbi-yishmael-b-elisha») v ↔ visible common v ∧ v .blood := by
  simp [visible,needed]; grind
theorem proper : ∃ v, visible common v ∧ ¬ visible (needed «rabbi-yishmael-b-elisha») v := by
  exact ⟨fun e => e ≠ .blood,by simp [visible,common,needed]⟩
theorem count : words.drop 10 = ["אף","דם","צפור"] ∧ (needed «rabbi-yishmael-b-elisha»).length = common.length + 1 := by decide

end Talmud.VisibleElements
