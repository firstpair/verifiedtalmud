import VerifiedTalmud.Catalog
/-! 11:2:7. The flags mark sap oozing from the fruit and a liquid foul from the outset. The concession removes the second kind. The Mishnah’s dispute concerns sap that was not foul from the start. -/
namespace Talmud.EliezerConcedesOnLiquids
open Catalog

def words : List String := ["חֲבֵרַיָיא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "מוֹדֶה", "רִבִּי", "לִיעֶזֶר", "לַחֲכָמִים", "בְּמַשְׁקֶה", "סָרוּחַ", "מֵעִיקָּרוֹ", "שֶׁהוּא", "טָמֵא.", "וְהָתַנִּינָן", "הַמּוֹהֵל", "הַיּוֹצֵא", "מֵהֶן", "רִבִּי", "לִיעֶזֶר", "מְטָהֵר", "וַחֲכָמִים", "מְטַמְּאִין.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "מוֹדֶה", "רִבִּי", "לִיעֶזֶר", "לַחֲכָמִים", "בְּמֵי", "יַם", "הַגָּדוֹל", "שֶׁאֲפִילוּ", "הֵן", "סְרוּחִין", "הַתּוֹרָה", "קָרָא", "אוֹתָן", "מַיִם.", "וּלְמִקְוֵה", "הַמַּיִם", "קָרָא", "יַמִּים.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "מוֹדֵי", "רִבִּי", "לִיעֶזֶר", "לַחֲכָמִים", "בְּמֵי", "תַּרְדִּין", "וּבְמֵי", "שְׂלָקוֹת", "שֶׁאֵינָן", "מַכְשִׁירִין."]

abbrev pureForEliezer (sap spoiledFromStart : Bool) := sap && !spoiledFromStart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["לִיעֶזֶר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 23).take 1 = ["אִילָא"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 46).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 51).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 9 = ["מוֹדֶה", "רִבִּי", "לִיעֶזֶר", "לַחֲכָמִים", "בְּמַשְׁקֶה", "סָרוּחַ", "מֵעִיקָּרוֹ", "שֶׁהוּא", "טָמֵא."]) ∧
    (pureForEliezer s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 8 = ["הַמּוֹהֵל", "הַיּוֹצֵא", "מֵהֶן", "רִבִּי", "לִיעֶזֶר", "מְטָהֵר", "וַחֲכָמִים", "מְטַמְּאִין."]) ∧
    (pureForEliezer true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EliezerConcedesOnLiquids
