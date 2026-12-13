import VerifiedTalmud.Catalog

namespace Talmud.CourtDistricts
open Catalog

/- SOURCE: Jerusalem Makkot 1:8:2. Town and district appointments
versus Dostai's tribal principle. MODELING: Test compatibility under
one fixed tribal assignment for each geographical unit. Jurisdiction
and number of judges are outside the model. -/
variable {Town District Tribe : Type}

def localRule (p : Person) (zone : Town → District) (people : Town → Tribe)
    (court : District → Tribe) :=
  p = «rabbi-dostai-b-r-yannai» ∧ ∀ t, court (zone t) = people t

theorem sameDistrict (z : Town → District) (p : Town → Tribe) (c : District → Tribe)
    (h : localRule «rabbi-dostai-b-r-yannai» z p c) (a b : Town) (e : z a = z b) :
    p a = p b := by
  rw [← h.2 a,← h.2 b,e]

theorem exactCondition (z : Town → District) (p : Town → Tribe)
    (rep : District → Town) (inside : ∀ d, z (rep d) = d) :
    (∃ c, localRule «rabbi-dostai-b-r-yannai» z p c) ↔
      ∀ a b, z a = z b → p a = p b := by
  constructor
  · rintro ⟨c,h⟩
    exact sameDistrict z p c h
  · intro h
    exact ⟨fun d => p (rep d),rfl,fun t => h _ _ (inside _)⟩

theorem refinement {Smaller : Type} (z : Town → Smaller) (merge : Smaller → District)
    (p : Town → Tribe) (c : District → Tribe)
    (h : localRule «rabbi-dostai-b-r-yannai» (merge ∘ z) p c) :
    localRule «rabbi-dostai-b-r-yannai» z p (c ∘ merge) := by
  exact ⟨rfl,h.2⟩

theorem converseFails :
    localRule «rabbi-dostai-b-r-yannai» (id : Bool → Bool) id id ∧
    ¬ ∃ c, localRule «rabbi-dostai-b-r-yannai» (fun _ : Bool => ()) id c := by
  refine ⟨⟨rfl, fun _ => rfl⟩,?_⟩
  rintro ⟨c,h⟩
  exact Bool.noConfusion (sameDistrict _ _ c h true false rfl)

end Talmud.CourtDistricts
