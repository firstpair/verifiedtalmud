import VerifiedTalmud.Catalog

/-!
# Knowledge after a lamb returns

SOURCE: Bava Kamma 118a:11–15, 118b:4–8. The four reported readings
differ over the force of a complete count and prior knowledge of theft.
Rav Zevid's report of Rava separately examines the bailee's domain.

SOURCE: Jerusalem Talmud Bava Kamma 10:8:1–2 (Venice). The report of
Rabbi Yohanan requires notice after known theft. Reish Lakish calls
for notice even when the owner was unaware. Follow Guggenheimer on
a complete count substituting for notice for him in the latter case.

MODELING: Ordinary lamb already restored, then lost again. Notice
means actual knowledge of return, stronger than a complete count.
Exclude distinctive animals and the bailee unless explicitly stated.
The output is release from further responsibility, not title.
-/

namespace Talmud.ReturnedLamb
open Catalog

def bavli (p : Person) (k count notice : Prop) : Prop :=
  notice ∨
  (p = rav ∧ ¬ k ∧ count) ∨
  (p = «shmuel-(amora)» ∧ count) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ (¬ k ∨ count)) ∨
  (p = «rav-chisda» ∧ k ∧ count)

theorem reverse_count (k c n : Prop) :
    (¬ (bavli rav k c n ↔ bavli «rav-chisda» k c n)) ↔ c ∧ ¬ n := by
  simp [bavli, rav, «rav-chisda», «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  grind

theorem union_of_readings (k c n : Prop) :
    bavli «shmuel-(amora)» k c n ↔ bavli rav k c n ∨ bavli «rav-chisda» k c n := by
  simp [bavli, rav, «rav-chisda», «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  grind

theorem count_unnecessary (k c n : Prop) :
    (bavli «rabbi-yochanan-b-napacha» k c n ∧ ¬ bavli «shmuel-(amora)» k c n) ↔
    ¬ k ∧ ¬ c ∧ ¬ n := by
  simp [bavli, rav, «rav-chisda», «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  grind

theorem all_four (k c n : Prop) :
    (bavli rav k c n ∧ bavli «shmuel-(amora)» k c n ∧
      bavli «rabbi-yochanan-b-napacha» k c n ∧ bavli «rav-chisda» k c n) ↔ n := by
  simp [bavli, rav, «rav-chisda», «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  grind

def jerusalem (p : Person) (k count notice : Prop) : Prop :=
  notice ∨ (¬ k ∧ (p = «rabbi-yochanan-b-napacha» ∨
    (p = «rabbi-shimon-b-lakish» ∧ count)))

theorem notice_gap (k c n : Prop) :
    (jerusalem «rabbi-yochanan-b-napacha» k c n ∧
      ¬ jerusalem «rabbi-shimon-b-lakish» k c n) ↔ ¬ k ∧ ¬ c ∧ ¬ n := by
  simp [jerusalem, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  grind

theorem two_reports (k c n : Prop) :
    (¬ (bavli «rabbi-yochanan-b-napacha» k c n ↔
        jerusalem «rabbi-yochanan-b-napacha» k c n)) ↔ k ∧ c ∧ ¬ n := by
  simp [bavli, jerusalem, rav, «rav-chisda», «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  grind

theorem parallel_readings (k c n : Prop) :
    jerusalem «rabbi-shimon-b-lakish» k c n ↔ bavli rav k c n := by
  simp [bavli, jerusalem, rav, «rav-chisda», «shmuel-(amora)»,
        «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]

/-- Explicitly setting aside the disputed identity of the conspicuous
object, test the reading that it makes the return apparent. -/
def apparent (p : Person) (distinct notice : Prop) :=
  notice ∨ (p = «rabbi-elazar-b-pedat» ∧ distinct)

theorem obvious_return (k c n d : Prop) :
    (jerusalem «rabbi-shimon-b-lakish» k c (apparent «rabbi-elazar-b-pedat» d n) ∧
      ¬ jerusalem «rabbi-shimon-b-lakish» k c n) ↔ d ∧ ¬ n ∧ (k ∨ ¬ c) := by
  simp [jerusalem, apparent, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  grind

def bailee (reporter source teacher : Person) (own notice : Prop) :=
  reporter = «rav-zevid» ∧ source = rava ∧
    (notice ∨ (own ∧ teacher = «rabbi-yishmael-b-elisha»))

theorem bailee_gap (own n : Prop) :
    (bailee «rav-zevid» rava «rabbi-yishmael-b-elisha» own n ∧
      ¬ bailee «rav-zevid» rava «rabbi-akiva» own n) ↔ own ∧ ¬ n := by
  simp [bailee, «rabbi-yishmael-b-elisha», «rabbi-akiva»]
  grind

end Talmud.ReturnedLamb
