import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:1:13. Rabbi Yaakov bar Aha reports Rabbi Yehuda bar Pazi’s preservation of sanctification despite later discovery.
MODEL: Model applicability of the stated defense only, with an actual sanctification at s and discovery at d. Discovery at or before the decision lies outside the defense.
-/
namespace Talmud.LaterPerjuryCalendar
open Catalog

def test (v w : Person) (h : Prop) (s d : Nat) := v=«rabbi-yaakov-b-acha» ∧ w=«rabbi-yehudah-b-pazi» ∧ (h ∧ s<d)

def attribution13 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "קִידְּשׁוּהוּ", "וְאַחַר", "כָּךְ", "נִמְצְאוּ", "הָעֵדִים", "זוֹמְמִין", "הֲרֵי", "זוֹ", "מְקוּדָּשׁ.", "קָם", "רִבִּי", "יוֹסָה", "עִם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי.", "אָמַר", "לֵיהּ", "אַתְּ", "שָׁמַעַת", "מִן", "אָבוּךְ", "הָדָא", "מִילְתָא", "אָמַר", "לֵיהּ", "כֵּן.", "רִבִּי", "אַבָּא", "אָמַר", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵין", "מְדַקְדְקִין", "בְּעֵידֵי", "הַחוֹדֶשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((attribution13.drop 4).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-assi» then decide ((attribution13.drop 21).take 2 = ["רִבִּי", "יוֹסָה"]) else
  if p = «rabbi-abba» then decide ((attribution13.drop 39).take 2 = ["רִבִּי", "אַבָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 43).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem criterion (s d n : Nat) (h : Prop) (q : test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h s d) :
    (participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h (s+n) d ↔ n<d-s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yehudah-b-pazi»] at * <;> grind

theorem boundary (s d n : Nat) (h : Prop) (q : test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h s d) :
    (participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h (s+n) (d+n) ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-yehudah-b-pazi» h d s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-yehudah-b-pazi»] at * <;> grind

end Talmud.LaterPerjuryCalendar
