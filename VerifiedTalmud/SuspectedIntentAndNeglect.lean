import VerifiedTalmud.Catalog
/-! 121a:1–2, 121a:3. The unassigned reports from Rav Huna and Rav Ḥisda can address different defects. Pair improper intent with suspicion and leftovers with negligence. For each defect exactly one of those explanations is selected, without assigning names to sides. Use a common unit and assume an olive bulk is smaller than an egg bulk. Compare following the prohibition’s threshold with following that of food impurity. No precise ratio is required. -/
namespace Talmud.SuspectedIntentAndNeglect
open Catalog

def paragraph1 : List String := ["חד", "תני", "אפיגול", "וחד", "תני", "אנותר"]
def paragraph2 : List String := ["מאן", "דתני", "אפיגול", "משום", "חשדי", "כהונה", "מאן", "דתני", "אנותר", "משום", "עצלי", "כהונה"]
def paragraph3 : List String := ["חד", "אמר", "כזית", "וחד", "אמר", "כביצה", "מאן", "דאמר", "כזית", "כאיסורו", "ומאן", "דאמר", "כביצה", "כטומאתו:"]
def context120bp15 : List String := ["הפיגול", "והנותר", "מטמא", "את", "הידים", "וכו:", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "משום", "חשדי", "כהונה", "וחד", "אמר", "משום", "עצלי", "כהונה", "חד", "אמר", "כזית", "וחד", "אמר", "כביצה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def protectedAgainst (wrongIntent suspect : Bool) := wrongIntent == suspect
def reaches (amount threshold : Nat) := decide (threshold ≤ amount)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context120bp15.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((context120bp15.drop 8).take 2 = ["ורב", "חסדא"]) else
  false

theorem differentRisks (i : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["חד", "תני", "אפיגול", "וחד", "תני", "אנותר"] ∧
     (words.drop 9).take 3 = ["משום", "חשדי", "כהונה"] ∧
     (words.drop 15).take 3 = ["משום", "עצלי", "כהונה"]) ∧
    (protectedAgainst i true = !protectedAgainst i false ∧ (protectedAgainst i true = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem differentMeasures (n olive egg : Nat) :
    ((context120bp15.drop 20).take 6 = ["חד", "אמר", "כזית", "וחד", "אמר", "כביצה"] ∧
     (words.drop 24).take 8 = ["מאן", "דאמר", "כזית", "כאיסורו", "ומאן", "דאמר", "כביצה", "כטומאתו:"]) ∧
    (olive < egg → (reaches n olive ≠ reaches n egg ↔ olive ≤ n ∧ n < egg)) := by
  refine ⟨by decide, ?_⟩
  simp [reaches] <;> omega

end Talmud.SuspectedIntentAndNeglect
