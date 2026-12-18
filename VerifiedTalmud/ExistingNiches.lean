import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExistingNiches
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:6:2.
MODELING: Compare stated examples of preparing an existing niche. Use positive widening and lengthening as separate changes. Count sides along a dimension, so two different dimensions need not be extended in the same direction. The amounts measure totals over the sides and individual changes may be fractional. On a narrow reading of the one-side description test Hiyya’s express extension to two sides. This does not establish rejection of every unmentioned case. -/

def illustrated (p : Person) (l w sides : Nat) :=
  0 < l ∧ 0 < w ∧ (sides = 1 ∨ (p = «rabbi-chiyya» ∧ sides = 2))

def attribution2 : List String := ["הלכה:", "אֵי", "זֶהוּ", "חִינּוּךְ", "קֵבָרוֹת.", "רִבִּי", "יוֹסֶי", "בַּר", "נוֹהֲרַיי", "אָמַר.", "סָדוֹ", "בַסִּיד.", "רַב", "חִסְדָּא", "אָמַר.", "אִם", "הָיָה", "אָרוֹךְ", "מְקַצְּרוֹ.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "מַאֲרִיךְ", "בּוֹ", "מִצַּד", "אֶחָד", "וּמַרְחִיב", "בּוֹ", "מִצַּד", "אֶחָד.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "מַאֲרִיךְ", "בּוֹ", "וּמַרְחִיב", "בּוֹ", "בֵּין", "מִצַּד", "אֶחָד", "בֵּין", "מִשְּׁנֵי", "צְדָדִין."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbi-nahorai» then decide ((attribution2.drop 5).take 4 = ["רִבִּי", "יוֹסֶי", "בַּר", "נוֹהֲרַיי"]) else
  if p = «rav-chisda» then decide ((attribution2.drop 12).take 3 = ["רַב", "חִסְדָּא", "אָמַר."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution2.drop 19).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem added (a b n : Nat) :
    (participant «rebbi-yose-b-rebbi-nahorai» = true ∧
     participant «rav-chisda» = true) ∧
    ((illustrated «rabbi-chiyya» a b n ∧ ¬illustrated «rabbi-yehoshua-b-levi» a b n)
      ↔ 0 < a ∧ 0 < b ∧ n = 2) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yehoshua-b-levi» ≠ «rabbi-chiyya» := by decide
  unfold illustrated
  grind

theorem threshold (k : Nat) :
    (participant «rebbi-yose-b-rebbi-nahorai» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((∃ x y, x+y = k ∧ illustrated «rabbi-chiyya» x y 2) ↔ 2 ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp only [illustrated]
  constructor
  · rintro ⟨_,_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨1,k-1,by omega,by omega,by omega,by simp⟩

theorem noTotals :
    (participant «rebbi-yose-b-rebbi-nahorai» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (¬∃ f : Nat → Prop, ∀ x y, f (x+y) ↔ illustrated «rabbi-chiyya» x y 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a := h 1 1
  have b := h 0 2
  simp [illustrated] at a b
  contradiction

end Talmud.ExistingNiches
