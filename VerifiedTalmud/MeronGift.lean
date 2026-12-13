import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 156b:2-3. Eliezer offers the land-mediated gift at Jerusalem as evidence. The Sages answer that the donor was healthy.
MODEL: Contrast requiring formal acquisition for every donor with allowing verbal gifts on a deathbed. Assume all ordinary prerequisites.
-/
namespace Talmud.MeronGift
open Catalog

def passes (v : Option Person) (healthy act : Prop) :=
  act ∨ (v≠some «rabbi-eliezer-b-hyrcanus» ∧ ¬healthy)

theorem different (h a : Prop) :
    passes none h a ∧ ¬passes (some «rabbi-eliezer-b-hyrcanus») h a ↔ ¬h ∧ ¬a := by
  simp [passes] <;> grind

theorem insufficient (h : Prop) :
    passes (some «rabbi-eliezer-b-hyrcanus») h True ∧ passes none h True := by
  simp [passes]

end Talmud.MeronGift
