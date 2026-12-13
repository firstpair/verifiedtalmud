import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 5:3:5. Rav and Samuel on an ox sold to a broker, compared with their divergent Jubilee rulings.
MODEL: Test initial validity, not later retention. Use the three named buyer roles.
-/
namespace Talmud.BrokerPurchase
open Catalog

inductive Buyer where | farmer | butcher | broker
open Buyer
def sale (v : Person) (b : Buyer) :=
  b = butcher ∨ (b = broker ∧ v = «shmuel-(amora)»)
def jubilee (v : Person) := v = «rav»

theorem diagnostic (b : Buyer) :
    (sale «shmuel-(amora)» b ∧ ¬ sale «rav» b) ↔ b=broker := by
  cases b <;> simp [sale, «rav», «shmuel-(amora)»]

theorem reversal (b : Buyer) :
    ((sale «rav» b ↔ ¬ jubilee «rav») ∧
      (sale «shmuel-(amora)» b ↔ ¬ jubilee «shmuel-(amora)»)) ↔ b=broker := by
  cases b <;> simp [sale,jubilee, «rav», «shmuel-(amora)»]

theorem noRanking :
    ¬ ((∀ b, sale «rav» b → sale «shmuel-(amora)» b) ∧
       (jubilee «rav» → jubilee «shmuel-(amora)»)) ∧
    ¬ (∀ b, sale «shmuel-(amora)» b → sale «rav» b) := by
  simp [sale,jubilee, «rav», «shmuel-(amora)»]

end Talmud.BrokerPurchase
