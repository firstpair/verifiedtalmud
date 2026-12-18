import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BasketAttribution
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:4:9–10.
MODELING: Two speakers, two remarks. Abstract the proposed link from the silver-bowl question to the vessel remark as a conditional premise, not a fact of grammar. -/

def split (a b : Person) (vessel vegetables : Person) :=
  (vessel = a ∧ vegetables = b) ∨ (vessel = b ∧ vegetables = a)

def attribution10 : List String := ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יִרְמְיָה.", "חַד", "אָמַר", "מְחַזֵּר", "מָנָא.", "וֶחָרָנָה", "אָמַר", "מְחַזֵּר", "פַּטִּירִין", "עִם", "יַרְקוֹנִין.", "דְּאַתְּ", "אָמַר", "פַּטִּירִין", "עִם", "מְרוֹרִין.", "וְלָא", "יָדְעִינָן", "מָאן", "אָמַר", "דָּא", "וּמָאן", "אָמַר", "דָּא.", "מִן", "מַה", "דְּאָמַר", "רִבִּי", "יוֹנָה", "מַהוּ", "לַהֲבִיאָן", "בְּתַמְחוּיִין", "שֶׁלְכֶּסֶף.", "הֲוֵי", "הוּא", "דְּאָמַר", "דִּמְחַזֵּר", "מָנָא.", "דִּי", "אָמַר", "סַלָּה.", "(דִּ)רִבִּי", "פִינְחָס", "אָמַר.", "מְחַזֵּר", "פַּטִּימִין", "בְּנֵי", "תוֹרִין.", "דִּי", "אָמַר", "תּוֹרִין", "וּבְנֵי", "תוֹרִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((attribution10.drop 44).take 2 = ["(דִּ)רִבִּי", "פִינְחָס"]) else
  false

theorem identifies (v g : Person)
    (s : split «rabbi-yonah» «rabbi-yirmeyah» v g) :
    (participant «rabbi-pinchas» = true) ∧
    (v = «rabbi-yonah» ↔ g = «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yonah» ≠ «rabbi-yirmeyah» := by decide
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne,Ne.symm ne]

theorem dependsOnLink (asks : Prop) :
    (participant «rabbi-pinchas» = true) ∧
    ((∀ v g, split «rabbi-yonah» «rabbi-yirmeyah» v g →
      (asks → v = «rabbi-yonah») → g = «rabbi-yirmeyah») ↔ asks) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact (by decide : «rabbi-yonah» ≠ «rabbi-yirmeyah»)
      (h _ _ (Or.inr ⟨rfl,rfl⟩) (fun a => (k a).elim))
  · intro a v g h k
    exact (identifies v g h).2.mp (k a)

end Talmud.BasketAttribution
