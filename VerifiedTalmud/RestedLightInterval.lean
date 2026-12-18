import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:5:9. Rabbi Abbahu transmits Rabbi Yohanan’s reason for a blessing at the close of Yom Kippur.
MODEL: Compare a day from a through just before b with a rest interval from s through just before t. The test is full coverage for the stated rationale only. No general law of flames is inferred.
-/
namespace Talmud.RestedLightInterval
open Catalog

def test (v w : Person) (a b s t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a<b ∧ s≤a ∧ b≤t)

def attribution9 : List String := ["רַב", "הוּנָא", "בְשֵׁם", "[רַב]", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אַף", "בְּמוֹצָאֵי", "יוֹם", "הַכִּיפּוּרִים", "מְבָרֵךְ", "עָלֶיהָ", "שֶׁכְּבָר", "שָׁבַת", "הָאוֹר", "כָּל", "אוֹתוֹ", "הַיּוֹם."]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution9.drop 0).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rav» then decide ((attribution9.drop 2).take 2 = ["בְשֵׁם", "[רַב]"]) else
  false

theorem criterion (a b s t : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b s t) :
    (participant «rav-huna» = true ∧
     participant «rav» = true) ∧
    (b-a≤t-s ∧ (b-a=t-s ↔ s=a ∧ b=t)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b s t k : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b s t) :
    (participant «rav-huna» = true ∧
     participant «rav» = true) ∧
    (test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b (s+k) (t-k) ↔ k≤min (a-s) (t-b)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RestedLightInterval
