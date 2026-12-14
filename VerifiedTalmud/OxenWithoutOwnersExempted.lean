import VerifiedTalmud.Catalog
/-! 4:7:1. The first flag marks Rabbi Yehuda’s view, the second that the ox has an owner. The anonymous mishna sentences every listed ox; Rabbi Yehuda exempts those that have no owners. Six kinds are listed (woman, orphans, guardian, wild, Temple property, heirless proselyte); Rabbi Yehuda exempts the last three, leaving three. Rabbi Yehuda of the Mishnah is rabbi-yehudah-b-ilai. -/
namespace Talmud.OxenWithoutOwnersExempted
open Catalog

def words : List String := ["משנה:", "שׁוֹר", "הָאִשָּׁה", "שׁוֹר", "הַיְתוֹמִין", "שׁוֹר", "אֶפִּיטְרוֹפּוֹס", "שׁוֹר", "הַמִּדְבָּר", "שׁוֹר", "הַהֶקְדֵּשׁ", "שׁוֹר", "הַגֵּר", "שֶׁמֶּת", "וְאֵין", "לוֹ", "יוֹרְשִׁין", "הֲרֵי", "אֵלּוּ", "חַיָיבִין", "מִיתָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "שׁוֹר", "הַמִּדְבָּר", "שׁוֹר", "הַהֶקְדֵּשׁ", "שׁוֹר", "הַגֵּר", "שֶׁמֶּת", "וְאֵין", "לוֹ", "יוֹרְשִׁין", "פְּטוּרִין", "מִן", "הַמִּיתָה", "מִפְּנֵי", "שֶׁאֵין", "לָהֶן", "בְּעָלִים."]

abbrev stoned (yehudaView hasOwner : Bool) : Bool := !yehudaView || hasOwner
abbrev liableKinds (p : Person) : Nat := if p = «rabbi-yehudah-b-ilai» then 3 else 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (y o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["פְּטוּרִין", "מִן", "הַמִּיתָה", "מִפְּנֵי", "שֶׁאֵין", "לָהֶן"]) ∧
    (stoned y o = true ↔ (y = false ∨ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 16 = ["שׁוֹר", "הָאִשָּׁה", "שׁוֹר", "הַיְתוֹמִין", "שׁוֹר", "אֶפִּיטְרוֹפּוֹס", "שׁוֹר", "הַמִּדְבָּר", "שׁוֹר", "הַהֶקְדֵּשׁ", "שׁוֹר", "הַגֵּר", "שֶׁמֶּת", "וְאֵין", "לוֹ", "יוֹרְשִׁין"]) ∧
    (liableKinds «rabbi-yehudah-b-ilai» = 3 ∧ liableKinds «rabbi-yehudah-b-ilai» + 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxenWithoutOwnersExempted
