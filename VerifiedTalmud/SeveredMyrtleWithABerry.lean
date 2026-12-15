import VerifiedTalmud.Catalog
/-! 33a:4. The first flag says the top was severed, the second that a berry grew in its place. A severed top makes it unfit unless a berry grew there. The teacher, Ulla bar Ḥinnana, has no catalog entry and is left unnamed. A berry that grew in place of the severed top makes it fit. -/
namespace Talmud.SeveredMyrtleWithABerry
open Catalog

def words : List String := ["נקטם", "ראשו:", "תני", "עולא", "בר", "חיננא", "נקטם", "ראשו", "ועלתה", "בו", "תמרה", "כשר"]

abbrev fitMyrtle (severed berry : Bool) : Bool := !severed || berry

theorem textualCase (s b : Bool) :
    ((words.drop 6).take 2 = ["נקטם", "ראשו"]) ∧
    (fitMyrtle s b = false ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ועלתה", "בו", "תמרה", "כשר"]) ∧
    (fitMyrtle true true = true ∧ fitMyrtle true false = false ∧ fitMyrtle false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveredMyrtleWithABerry
