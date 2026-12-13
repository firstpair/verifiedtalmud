import VerifiedTalmud.Catalog

namespace Talmud.VowUsage
open Catalog

/- SOURCE: Jerusalem Nazir 6:9:2 and Jerusalem Nedarim 6:1:1–2.
The parallels first contrast ordinary and scriptural usage, then
qualify the latter as operating only towards stringency. In Nazir the
concession has the spelling אושעיה while the final qualification and
both lines of Nedarim have יאשיה. We do not resolve that variant.
MODELING: For each expression consider two predicates on possible
referents. Read the qualified extension minimally, as their union.
Jonah of Bostra supports the scriptural example's regularity, not a
position on how to apply a vow. -/

variable {α : Type}

def restricts (speaker : Person) (usual biblical : α → Prop) (x : α) :=
  (speaker = «rabbi-yochanan-b-napacha» ∧ usual x) ∨
  (speaker = «rabbi-yoshiah» ∧ (usual x ∨ biblical x))

theorem leastExtension (u b candidate : α → Prop)
    (first : ∀ x, u x → candidate x) (second : ∀ x, b x → candidate x) :
    ∀ x, restricts «rabbi-yoshiah» u b x → candidate x := by
  intro x h
  rcases h with ⟨_,h⟩ | ⟨_,h|h⟩
  · exact first x h
  · exact first x h
  · exact second x h

theorem contrast (u b : α → Prop) (x : α) :
    (restricts «rabbi-yoshiah» u b x ∧ ¬ restricts «rabbi-yochanan-b-napacha» u b x)
      ↔ b x ∧ ¬ u x := by
  simp [restricts,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»]
  grind

theorem equivalent (u b : α → Prop) :
    (∀ x, restricts «rabbi-yoshiah» u b x ↔ restricts «rabbi-yochanan-b-napacha» u b x)
      ↔ ∀ x, b x → u x := by
  simp [restricts,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»]

theorem exclusiveReading (u b : α → Prop) :
    (∀ x, restricts «rabbi-yoshiah» u b x ↔ b x) ↔ ∀ x, u x → b x := by
  simp [restricts,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»]

theorem lastDay (u b : α → Prop) (day : α) (common : u day) (narrow : ¬ b day) :
    restricts «rabbi-yochanan-b-napacha» u b day ∧
    restricts «rabbi-yoshiah» u b day ∧
    ¬ (∀ x, restricts «rabbi-yoshiah» u b x ↔ b x) := by
  exact ⟨.inl ⟨rfl,common⟩,.inr ⟨rfl,.inl common⟩,
    fun h => narrow ((exclusiveReading u b).mp h day common)⟩

def regular (via : Person) (biblical : α → Prop) (roast : α) :=
  via = «rebbi-jonah-from-bostra» ∧ biblical roast

theorem roastTest (u b : α → Prop) (roast : α) (ordinary : ¬ u roast)
    (cited : regular «rebbi-jonah-from-bostra» b roast) :
    restricts «rabbi-yoshiah» u b roast ∧ ¬ restricts «rabbi-yochanan-b-napacha» u b roast := by
  exact (contrast u b roast).mpr ⟨cited.2,ordinary⟩

theorem neitherReplacesOther (u b : α → Prop) (x y : α)
    (hx : b x ∧ ¬ u x) (hy : u y ∧ ¬ b y) :
    ¬ (∀ z, restricts «rabbi-yoshiah» u b z ↔ restricts «rabbi-yochanan-b-napacha» u b z) ∧
    ¬ (∀ z, restricts «rabbi-yoshiah» u b z ↔ b z) := by
  exact ⟨fun k => hx.2 ((equivalent _ _).mp k x hx.1),
         fun k => hy.2 ((exclusiveReading _ _).mp k y hy.1)⟩

end Talmud.VowUsage
