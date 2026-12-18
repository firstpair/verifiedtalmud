import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BereavedQuorum
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w b : Nat) (a : Prop) := p=«rabbi-yirmeyah» ∧ ((a → 7≤w ∧ 7≤b))

def attribution4 : List String := ["אֵין", "אוֹמְרִים", "בִּרְכַּת", "אֲבֵלִים", "וַחֲתָנִים.", "תַּנֵּי.", "אוֹמְרִים", "בִּרְכַת", "חֲתָנִים", "כָּל", "שִׁבְעָה.", "רִבִּי", "יִרְמְיָה", "סְבַר", "מֵימַר.", "מַפְקִין", "כַּלָּתָה", "כָל", "שִׁבְעָה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵה.", "וְהָא", "תַנֵּי", "רִבִּי", "חִיָיה.", "אוֹמֵר", "בִּרְכַּת", "אֲבֵילִים", "כָּל", "שִׁבְעָה.", "אִית", "לָךְ", "מֵימַר.", "מַפְקִין", "מֵיתָא", "כָל", "שִׁבְעָה.", "מַאי", "כְדוֹן.", "מַה", "כָאן", "מְשַׂמֵּחַ", "עִמּוֹ", "אַף", "כָּאן", "מְנַחֵם", "עִמּוֹ.", "מַה", "כָאן", "מַזְכִּירִין", "אַף", "כָּאן", "מַזְכִּירִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 21).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rabbi-chiyya» then decide ((attribution4.drop 25).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem objection (w b : Nat) (a : Prop) (x : analogy «rabbi-yirmeyah» w b a) (h : b=1) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (¬a ∧ ¬analogy «rabbi-yirmeyah» w b True) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

theorem distinction (w : Nat) (x : 7≤w) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (analogy «rabbi-yirmeyah» w 1 False ∧ ¬analogy «rabbi-yirmeyah» w 1 True ∧ analogy «rabbi-yirmeyah» w 7 True) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

end Talmud.BereavedQuorum
