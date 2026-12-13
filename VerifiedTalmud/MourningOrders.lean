import VerifiedTalmud.Catalog
/-! 27a:2–3. Beginning of the obligation to overturn beds. Distinguish the death of Gamliel the Elder from the two instructions. -/
namespace Talmud.MourningOrders
open Catalog

def words : List String := ["מעשה", "שמת", "רבן", "גמליאל", "הזקן", "כיון", "שיצא", "מפתח", "ביתו", "אמר", "להם", "רבי", "אליעזר", "כפו", "מטותיכם", "וכיון", "שנסתם", "הגולל", "אמר", "להם", "רבי", "יהושע", "כפו", "מטותיכם", "אמרו", "לו", "כבר", "כפינו", "על", "פי", "זקן"]

def threshold (speaker : Person) (exit burial : Nat) := if speaker = «rabbi-eliezer-b-hyrcanus» then exit else burial
def due (speaker : Person) (exit burial t : Nat) := threshold speaker exit burial ≤ t
def account (p : Person) := if p = «rabban-gamliel-hazaken-(i)» then [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] else []
theorem sequence : account «rabban-gamliel-hazaken-(i)» = [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] ∧
    words.take 5 = ["מעשה","שמת","רבן","גמליאל","הזקן"] ∧ words[13]? = words[22]? ∧ words[14]? = words[23]? := by decide
theorem interval (x b t : Nat) :
    (due «rabbi-eliezer-b-hyrcanus» x b t ∧ ¬ due «rabbi-yehoshua-b-hananyah» x b t) ↔ x ≤ t ∧ t < b := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [due,threshold,h]
theorem already (x b : Nat) (h : x < b) : due «rabbi-eliezer-b-hyrcanus» x b x ∧ ¬ due «rabbi-yehoshua-b-hananyah» x b x ∧ due «rabbi-yehoshua-b-hananyah» x b b := by
  have k : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [due,threshold,k,h]

end Talmud.MourningOrders
