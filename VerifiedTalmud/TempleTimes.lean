import VerifiedTalmud.Catalog

namespace Talmud.TempleTimes
open Catalog

/- MODELING: A central event can be an instant or a full interval.
The two applications below use independent scales. -/
def centered (lo start stop hi : Nat) : Prop :=
  lo ≤ start ∧ start ≤ stop ∧ stop ≤ hi ∧ start - lo = hi - stop

theorem unique_center (lo hi a b c d : Nat)
    (left : centered lo a b hi) (right : centered lo c d hi)
    (duration : b - a = d - c) : a = c ∧ b = d := by
  unfold centered at *
  omega

/- SOURCE: Jerusalem Talmud Yoma 3:2:3. One unit is the walking time
for one mil on the common scale. The unqualified Hanina is indexed
under Hanina bar Hama by convention. -/
def dawn (speaker : Person) (unit first east rise : Nat) : Prop :=
  speaker = «rabbi-chanina-b-chama» ∧ 0 < unit ∧
    east = first + 4 * unit ∧ rise = east + 4 * unit

theorem sunrise_span (unit first east rise : Nat)
    (h : dawn «rabbi-chanina-b-chama» unit first east rise) :
    first < east ∧ east < rise ∧ rise = first + 8 * unit ∧
    centered first east east rise := by
  unfold dawn at h
  unfold centered
  omega

theorem recover_east (unit first rise : Nat) (u : 0 < unit)
    (span : rise = first + 8 * unit) :
    ∃ east, dawn «rabbi-chanina-b-chama» unit first east rise ∧
      ∀ t, centered first t t rise → t = east := by
  have h : dawn «rabbi-chanina-b-chama» unit first (first+4*unit) rise :=
    ⟨rfl, u, rfl, by omega⟩
  refine ⟨_, h, fun t ht => ?_⟩
  exact (unique_center _ _ _ _ _ _ ht (sunrise_span _ _ _ _ h).2.2.2 (by omega)).1

/- SOURCE: The objection says Lot's route was longer. Zeira replies
that the angel leveled the way. MODELING: measure the travel effort
saved in walking ticks, leaving the actual geography unspecified. -/
def assisted (respondent traveler : Person) (usual saved elapsed : Nat) : Prop :=
  respondent = «rav-zera» ∧ traveler = lot ∧ usual = elapsed + saved

theorem route_objection (u a b c usual saved : Nat)
    (h : dawn «rabbi-chanina-b-chama» u a b c)
    (longer : 4*u < usual) :
    assisted «rav-zera» lot usual saved (b-a) ↔
      saved = usual - 4*u ∧ 0 < saved := by
  unfold dawn at h
  simp [assisted]
  omega

theorem route_underdetermined (u a b c : Nat)
    (h : dawn «rabbi-chanina-b-chama» u a b c) :
    ∀ k : Nat, 0 < k →
      assisted «rav-zera» lot (4*u+k) k (b-a) ∧ 4*u < 4*u+k := by
  unfold dawn at h
  intro k hk
  exact ⟨⟨rfl, rfl, by omega⟩, by omega⟩

/- SOURCE: Yoma 3:2:4. The reported star may appear early on one
occasion and late on another. Signed times allow offsets either way. -/
def variableStar (speaker : Person) (s₁ a₁ s₂ a₂ : Int) : Prop :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ s₁ < a₁ ∧ a₂ < s₂

theorem no_fixed_offset (s₁ a₁ s₂ a₂ : Int)
    (h : variableStar «rebbi-yose-b-rebbu-abun» s₁ a₁ s₂ a₂) :
    ¬ ∃ correction : Int, s₁ + correction = a₁ ∧ s₂ + correction = a₂ := by
  unfold variableStar at h
  omega

/- SOURCE: Jerusalem Talmud Pesachim 5:1:2–3. Rabbi Yehoshua ben Levi
and the teaching of Hanania ben Yehuda center one hour in the afternoon.
MODELING: one half of a seasonal hour has u positive ticks. The origin
is the beginning of the day. We test the preferred schedule alone. -/
def balance (speaker : Person) (u start stop : Nat) : Prop :=
  (speaker = «rabbi-yehoshua-b-levi» ∨ speaker = «hanania-b-jehudah») ∧
    0 < u ∧ centered (12*u) start stop (24*u) ∧ stop = start + 2*u

theorem derive_times (p : Person)
    (hp : p = «rabbi-yehoshua-b-levi» ∨ p = «hanania-b-jehudah»)
    (u start stop : Nat) (hu : 0 < u) :
    balance p u start stop ↔ start = 17*u ∧ stop = 19*u := by
  have ref : centered (12*u) (17*u) (19*u) (24*u) := by unfold centered; omega
  constructor
  · rintro ⟨_, _, h, hd⟩
    exact unique_center _ _ _ _ _ _ h ref (by omega)
  · rintro ⟨rfl, rfl⟩
    exact ⟨hp, hu, ref, by omega⟩

theorem five_half_hours (u a b : Nat) (h : balance «hanania-b-jehudah» u a b) :
    a - 12*u = 5*u ∧ 24*u - b = 5*u ∧ balance «rabbi-yehoshua-b-levi» u a b := by
  have eq := (derive_times _ (.inr rfl) u a b h.2.1).mp h
  exact ⟨by omega, by omega, (derive_times _ (.inl rfl) u a b h.2.1).mpr eq⟩

/- SOURCE: Pesachim 5:1:1,6,8. Restrict to Passover Eve itself on
Shabbat. Yishmael applies the weekday schedule and Akiva the Friday
schedule. Natan's "every day" is glossed as every Passover Eve. -/
def sabbath (speaker : Person) (u start stop : Nat) : Prop :=
  0 < u ∧ stop = start + 2*u ∧
    ((speaker = «rabbi-yishmael-b-elisha» ∧ start = 15*u) ∨
     (speaker = Person.akiva ∧ start = 13*u) ∨
     (speaker = «rabbi-natan-habavli» ∧ start = 17*u))

theorem three_schedules (u a b : Nat) (hu : 0 < u) :
    (sabbath Person.akiva u a b ↔ a = 13*u ∧ b = 15*u) ∧
    (sabbath «rabbi-yishmael-b-elisha» u a b ↔ a = 15*u ∧ b = 17*u) ∧
    (sabbath «rabbi-natan-habavli» u a b ↔ a = 17*u ∧ b = 19*u) := by
  have f : Person.akiva ≠ «rabbi-yishmael-b-elisha» := by decide
  have g : Person.akiva ≠ «rabbi-natan-habavli» := by decide
  have h : «rabbi-yishmael-b-elisha» ≠ «rabbi-natan-habavli» := by decide
  simp [sabbath, f, g, h, Ne.symm f, Ne.symm g, Ne.symm h]
  omega

theorem consecutive_slots (u a b c d e f : Nat)
    (x : sabbath Person.akiva u a b)
    (y : sabbath «rabbi-yishmael-b-elisha» u c d)
    (z : sabbath «rabbi-natan-habavli» u e f) :
    b = c ∧ d = e ∧ f - a = 6*u := by
  have ha := (three_schedules _ _ _ x.1).1.mp x
  have hb := (three_schedules _ _ _ y.1).2.1.mp y
  have hc := (three_schedules _ _ _ z.1).2.2.mp z
  omega

theorem centered_iff_natan (p : Person) (u a b : Nat) (h : sabbath p u a b) :
    balance «rabbi-yehoshua-b-levi» u a b ↔ p = «rabbi-natan-habavli» := by
  rw [derive_times _ (.inl rfl) _ _ _ h.1]
  have f : Person.akiva ≠ «rabbi-natan-habavli» := by decide
  have g : «rabbi-yishmael-b-elisha» ≠ «rabbi-natan-habavli» := by decide
  rcases h with ⟨hu, hb, (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)⟩ <;> simp [f, g] <;> omega

/- MODELING: 5:5:1 supplies three groups. Treat the half hours
between them in 5:1:8 as two gaps and allow service up to hour twelve.
No individual group duration or actual end time is given. -/
def fits (commentator : Person) (u finish x y z : Nat) : Prop :=
  commentator = «rebbi-yose-b-rebbu-abun» ∧ finish + x + u + y + u + z ≤ 24*u

theorem three_group_budget (u a b x y z : Nat)
    (h : sabbath «rabbi-natan-habavli» u a b) :
    fits «rebbi-yose-b-rebbu-abun» u b x y z ↔ x + y + z ≤ 3*u := by
  have hb := (three_schedules _ _ _ h.1).2.2.mp h
  simp [fits]
  omega

theorem equal_group_bound (u a b k : Nat)
    (h : sabbath «rabbi-natan-habavli» u a b) :
    fits «rebbi-yose-b-rebbu-abun» u b k k k ↔ k ≤ u := by
  rw [three_group_budget _ _ _ _ _ _ h]
  omega

end Talmud.TempleTimes
