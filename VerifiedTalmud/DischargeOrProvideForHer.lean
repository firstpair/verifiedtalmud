import VerifiedTalmud.Catalog
/-! 6:5:1. The flags mark that the husband said divorce and that he said provide. Without a word of divorce, he said nothing. The flags mark one led away in a neck-iron, one setting out by sea or caravan, and one dangerously ill. Rebbi Simeon Shezuri adds the dangerously ill. -/
namespace Talmud.DischargeOrProvideForHer
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "כִּתְבוּ", "גֵט", "וּתְנוּ", "לְאִשְׁתִּי", "גֵּרְשׁוּהָ", "כִּתְבוּ", "אִיּגֶרֶת", "וּתְנוּ", "לָהּ", "הֲרֵי", "אֵילּוּ", "יִכְתְּבוּ", "וְיִתְּנוּ.", "פִּטְּרוּהָ", "פַּרְנְסוּהָ", "עֲשׂוּ", "לָהּ", "כַּנּוֹמוֹס", "עֲשׂוּ", "לָהּ", "כְּרָאוּי", "לֹא", "אָמַר", "כְּלוּם.", "בָּרִאשׁוֹנָה", "הָיוּ", "אוֹמְרִים", "הַיּוֹצֵא", "בַּקּוֹלָר", "וְאָמַר", "כִּתְבוּ", "גֵט", "לְאִשְׁתִּי", "הֲרֵי", "אֵילּוּ", "יִכְתְּבוּ", "וְיִתְּנוּ.", "חָזְרוּ", "לוֹמַר", "אַף", "הַמְפָרֵשׁ", "וְהַיּוֹצֵא", "בַּשְּׁיָירָא.", "רִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי", "אוֹמֵר.", "אַף", "הַמְסוּכָּן."]

abbrev validInstruction (saidDivorce saidProvide : Bool) : Bool := saidDivorce
abbrev implied (neckIron traveller dangerouslyIll : Bool) : Bool := neckIron || traveller || dangerouslyIll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 46).take 2 = ["שִׁמְעוֹן", "שְׁזוּרִי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 15).take 11 = ["פִּטְּרוּהָ", "פַּרְנְסוּהָ", "עֲשׂוּ", "לָהּ", "כַּנּוֹמוֹס", "עֲשׂוּ", "לָהּ", "כְּרָאוּי", "לֹא", "אָמַר", "כְּלוּם."]) ∧
    (validInstruction false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n t : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 45).take 6 = ["רִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי", "אוֹמֵר.", "אַף", "הַמְסוּכָּן."]) ∧
    (implied n t true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

end Talmud.DischargeOrProvideForHer
