import VerifiedTalmud.Catalog
/-! 5:1:12. In Reish Lakish’s report from Bar Kappara, priority can be relative to the named color. For any ordered sequence, a first black ox is unique and has positive index when the animal at index zero is white. Interchanging black and white throughout the herd while also switching the color specified in the declaration preserves the selected position. -/
namespace Talmud.BarKapparaAndTheFirstOfItsColor
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "בַּר", "קַפָּרָא.", "אִם", "תּוֹפְשׂוֹ", "מִשֵּׁם", "שׁוֹר", "מִשֵּׁם", "רִאשׁוֹן.", "שׁוֹר", "שָׁחוֹר", "שֶׁיֵּצֵא", "מִבַּיִת", "רִאשׁוֹן.", "וְיָצָא", "לָבָן", "וְיָצְאוּ", "שְׁחוֹרִין", "אַחֲרָיו.", "אַתְּ", "תּוֹפְשׂוֹ", "מִשּׁוּם", "רֹאשׁ", "לַשְּׁחוֹרִים.", "שׁוֹר", "לָבָן", "שֶׁיֵּצֵא", "מִבֵּיתִי", "רִאשׁוֹן.", "וְיָצָא", "שָׁחוֹר", "וְיָצְאוּ", "לְבָנִים", "אַחֲרָיו.", "אַתְּ", "תּוֹפְשׂוֹ", "מִשּׁוּם", "רֹאשׁ", "לַלְּבָנִים.", "שׁוֹר", "שֶׁעָמַד", "עַל", "הָאֵבוּס.", "וְנִמְצָא", "רָבוּץ.", "רָבוּץ.", "וְנִמְצָא", "עוֹמֵד.", "יְהֵא", "בָהּ", "כְּהָדָא", "דָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "נִתְכַּוֵון", "לִתְרוֹם", "כְּרִי", "חִיטִּין", "וְתָרַם", "שְׂעוֹרִים.", "בַּלַּיְלָה", "לֹא", "עָשָׂה", "כְּלוּם.", "בַּיּוֹם", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "שְׁחַמְתִּית.", "וְנִמְצֵאת", "אַגְרוֹן.", "אֲפִילוּ", "בַּיּוֹם", "לֹא", "עָשָׂה", "כְּלוּם.", "אַיִל.", "לֹא", "כְּלוּם.", "עֵגֶל.", "אִין.", "דִּכְתִיב", "וְעֵגֶל", "בֶּן", "בָּקָר", "לְחַטָּאת.", "כֶּבֶשׂ.", "לֹא", "כְּלוּם.", "סְלָעִים.", "לֹא", "כְּלוּם.", "פּרוֹטְרוֹט.", "לֹא", "כְּלוּם.", "דֵּינָר", "זָהָב.", "קָדַשׁ."]

def firstOf (color : Nat → Bool) (chosen : Bool) (i : Nat) :=
  color i = chosen ∧ ∀ j, j < i → color j ≠ chosen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «bar-kappara» then decide ((words.drop 5).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase (color : Nat → Bool) (i j : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 13).take 5 = ["שׁוֹר", "שָׁחוֹר", "שֶׁיֵּצֵא", "מִבַּיִת", "רִאשׁוֹן."] ∧
     (words.drop 18).take 5 = ["וְיָצָא", "לָבָן", "וְיָצְאוּ", "שְׁחוֹרִין", "אַחֲרָיו."] ∧
     (words.drop 23).take 5 = ["אַתְּ", "תּוֹפְשׂוֹ", "מִשּׁוּם", "רֹאשׁ", "לַשְּׁחוֹרִים."]) ∧
    (color 0 = false → firstOf color true i → firstOf color true j → i = j ∧ 0 < i) := by
  refine ⟨by decide, ?_⟩
  intro h a b
  have hi : i ≠ 0 := by intro e; subst i; exact Bool.false_ne_true (h.symm.trans a.1)
  have u : ¬ i < j := fun e => b.2 i e a.1
  have v : ¬ j < i := fun e => a.2 j e b.1
  omega

theorem consequence (color : Nat → Bool) (chosen : Bool) (i : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 33).take 5 = ["וְיָצָא", "שָׁחוֹר", "וְיָצְאוּ", "לְבָנִים", "אַחֲרָיו."] ∧
     (words.drop 38).take 5 = ["אַתְּ", "תּוֹפְשׂוֹ", "מִשּׁוּם", "רֹאשׁ", "לַלְּבָנִים."]) ∧
    (firstOf (fun j => !color j) (!chosen) i ↔ firstOf color chosen i) := by
  refine ⟨by decide, ?_⟩
  simp [firstOf]

end Talmud.BarKapparaAndTheFirstOfItsColor
