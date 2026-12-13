import VerifiedTalmud.Catalog
/-! 121b:4. TEXT Three days in the oath and immediate sleep in the response. -/
namespace Talmud.SleeplessOath
open Catalog

def words : List String := ["אלא", "דלא", "ניים", "דאמר", "רבי", "יוחנן", "שבועה", "שלא", "אישן", "שלשה", "ימים", "מלקין", "אותו", "ויישן", "לאלתר"]

def timeline (p : Person) (pledged waitDays : Nat) := p = «rabbi-yochanan-b-napacha» ∧
  (words.drop 9).take 2 = ["שלשה","ימים"] ∧ pledged = 3 ∧
  words.drop 13 = ["ויישן","לאלתר"] ∧ waitDays = 0

theorem sequence : timeline «rabbi-yochanan-b-napacha» 3 0 ∧ words[7]? = some "שלא" ∧ words[8]? = some "אישן" := by
  unfold timeline; decide

theorem earlier (a b : Nat) (h : timeline «rabbi-yochanan-b-napacha» a b) : b < a ∧ a-b = 3 := by
  unfold timeline at h; omega

end Talmud.SleeplessOath
