import VerifiedTalmud.Catalog
/-! 4:1:9. Compare the local version with the school of Rebbi for this passage alone. Equality on the two recorded readings forces constancy on their two-element domain. Any common classification preserves equality of the two interpretations, even if it combines other distinct materials. -/
namespace Talmud.SawdustAndTheHouseOfRebbi
open Catalog

def words : List String := ["וּבִנְעוֹרֶת", "שֶׁל", "פִּשְׁתָּן", "וּבִנְסוֹרֶת", "שֶׁל", "חָרָשִׁין.", "אֲנָן", "תַּנִּינָן.", "נְסוֹרֶת.", "תַּנַּיי", "דְבֵית", "רִבִּי.", "נְעוֹרֶת.", "הָדָא", "אָמְרָה.", "הִיא", "הָדָא", "הִיא", "הָדָא."]

inductive Reading1811 where | nesoret | neoret deriving DecidableEq
abbrev agrees1811 {α : Type} (f : Reading1811 → α) := f .nesoret = f .neoret

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 2 = ["דְבֵית", "רִבִּי."]) else
  false

theorem textualCase {α : Type} (f : Reading1811 → α) :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 3 = ["אֲנָן", "תַּנִּינָן.", "נְסוֹרֶת."] ∧
     (words.drop 9).take 4 = ["תַּנַּיי", "דְבֵית", "רִבִּי.", "נְעוֹרֶת."]) ∧
    (agrees1811 f ↔ ∀ a b, f a = f b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h a b; unfold agrees1811 at h; cases a <;> cases b <;> simp [h]
  · exact fun h => h _ _

theorem consequence {α β : Type} (f : Reading1811 → α) (g : α → β) (h : agrees1811 f) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 6 = ["הָדָא", "אָמְרָה.", "הִיא", "הָדָא", "הִיא", "הָדָא."]) ∧
    (agrees1811 (g ∘ f)) := by
  refine ⟨by decide, ?_⟩
  exact congrArg g h

end Talmud.SawdustAndTheHouseOfRebbi
