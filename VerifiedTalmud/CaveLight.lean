import VerifiedTalmud.Catalog
/-! 19b:4. COUNTERFACTUAL Distinguish the attribution chain from the two biblical subjects. The premise is the homiletic account, not a physical claim. -/
namespace Talmud.CaveLight
open Catalog

def passage : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אלמלי", "נשתייר", "במערה", "שעמד", "בה", "משה", "ואליהו", "כמלא", "נקב", "מחט", "סדקית", "לא", "היו", "יכולין", "לעמוד", "מפני", "האורה"]

def decode (s : String) : Option Person :=
  if s = "יוחנן" then some «rabbi-yochanan-b-napacha» else if s = "משה" then some «moses» else
  if s = "ואליהו" then some «elijah» else none

theorem subjects :
    (passage.drop 7).filterMap decode = [«moses»,«elijah»] ∧
    (passage.take 7).filterMap decode = [«rabbi-yochanan-b-napacha»] := by decide

def claim (p : Person) (opening : Prop) (stand : Person → Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (opening → ∀ who ∈ [«moses»,«elijah»], ¬stand who)

theorem contraposition (opening : Prop) (stand : Person → Prop) (h : claim «rabbi-yochanan-b-napacha» opening stand)
    (s : stand «moses» ∨ stand «elijah») : ¬opening := by
  intro o
  exact s.elim (h.2 o _ (by simp)) (h.2 o _ (by simp))

end Talmud.CaveLight
