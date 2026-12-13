import VerifiedTalmud.Catalog
/-! 9:2:13. Read Rabbi Huna’s qualification as requiring three complete days in the rainy season. Under that reading a delay of one day changes the test only if two full days have elapsed. No rule of elapsed days alone agrees with the two-part criterion in both seasons. The same three-day interval already supplies opposite outcomes. The model concerns the clear sky clause. -/
namespace Talmud.HunaAndTheThreeDaysBeforeClearSkies
open Catalog

def words : List String := ["הָרוֹאֶה", "אֶת", "הַחַמָּה", "בִּתְקוּפָתָהּ", "וְאֶת", "הַלְּבָנָה", "בִּתְקוּפָתָהּ", "וְאֶת", "הָרָקִיעַ", "בְּטִיהֲרוֹ", "אוֹמֵר", "בָּרוּךְ", "עוֹשֶׂה", "בְּרֵאשִית.", "אָמַר", "רִבִּי", "חוּנָה", "הֲדָא", "דְתֵימַר", "בִּימוֹת", "הַגְּשָׁמִים", "בִּלְבַד", "לְאַחַר", "שְׁלֹשָׁה", "יָמִים.", "וְהֲדָא", "הִיא", "דִכְתִיב", "וְעַתָּה", "לֹא", "רָאוּ", "אוֹר", "וגו׳."]

def qualifies (rainy : Bool) (start observed : Nat) := rainy = true ∧ start+3 ≤ observed

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 15).take 2 = ["רִבִּי", "חוּנָה"]) else
  false

theorem textualCase (season : Bool) (a b : Nat) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 7).take 3 = ["וְאֶת", "הָרָקִיעַ", "בְּטִיהֲרוֹ"] ∧
     (words.drop 19).take 6 = ["בִּימוֹת", "הַגְּשָׁמִים", "בִּלְבַד", "לְאַחַר", "שְׁלֹשָׁה", "יָמִים."]) ∧
    ((¬ qualifies season a b ∧ qualifies season a (b+1)) ↔ season = true ∧ b = a+2) := by
  refine ⟨by decide, ?_⟩
  cases season <;> simp [qualifies] <;> omega

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 0).take 4 = ["הָרוֹאֶה", "אֶת", "הַחַמָּה", "בִּתְקוּפָתָהּ"] ∧
     (words.drop 7).take 3 = ["וְאֶת", "הָרָקִיעַ", "בְּטִיהֲרוֹ"] ∧
     (words.drop 19).take 3 = ["בִּימוֹת", "הַגְּשָׁמִים", "בִּלְבַד"]) ∧
    (¬ ∃ f : Nat → Prop, ∀ s a b, (f (b-a) ↔ qualifies s a b)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have x := (h true 0 3).mpr (by simp [qualifies]); have y := (h false 0 3).mp x; simp [qualifies] at y

end Talmud.HunaAndTheThreeDaysBeforeClearSkies
