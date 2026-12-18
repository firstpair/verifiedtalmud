import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:4:1-2. Rabbi Yohanan specifies pear seeds for the distinction between retaining and discarding teruma seeds.
MODEL: Restrict to the cited kinds. Consider two separately identifiable collections and count seeds still retained from each. No inference is drawn about a partial discard as a legal act.
-/
namespace Talmud.DiscardedSeedScope
open Catalog

def test (v : Person) (n d r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (d≤n ∧ r+d=n)

def attribution2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "בְּגַלְעִינֵי", "אַגַּסִּין", "וּקְרוּסְטוֹמֵלִין", "הִיא", "מַתְנִיתָא.", "אָמַר", "רִבִּי", "לִיעֶזֶר", "וַאֲפִילוּ", "תֵימַר", "בְּגַלְעִינֵי", "הָרוֹטֶב.", "בִּמְחוּסָּרוֹת", "לְמַצְמֵץ.", "וְהָא", "תַנִּינָן", "וְכֵן", "עֲצָמוֹת", "הֶקְדֵּשׁ", "אִית", "לָךְ", "מֵימַר", "בִּמְחוּסָּרוֹת", "לְמַצְמֵץ.", "לֹא", "בְּרָאשֵׁי", "כְנָפַיִם", "הַסְּחוּסִין.", "אָתָא", "רִבִּי", "אָבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בְּרָאשֵׁי", "כְנָפַיִם", "הַסְּחוּסִין", "הִיא", "מַתְנִיתָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution2.drop 10).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-abahu» then decide ((attribution2.drop 33).take 2 = ["רִבִּי", "אָבָּהוּ"]) else
  false

theorem criterion (n d r : Nat) (h : test «rabbi-yochanan-b-napacha» n d r) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((0<r ↔ d<n) ∧ (r=0 ↔ d=n)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (n d r m k s : Nat) (h : test «rabbi-yochanan-b-napacha» n d r) (q : test «rabbi-yochanan-b-napacha» m k s) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-abahu» = true) ∧
    (test «rabbi-yochanan-b-napacha» (n+m) (d+k) (r+s) ∧ (r+s=0 ↔ d=n ∧ k=m)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.DiscardedSeedScope
