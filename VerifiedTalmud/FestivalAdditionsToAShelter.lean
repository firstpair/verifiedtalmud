import VerifiedTalmud.Catalog
/-! 20:1:2. For an addition to an existing shelter, the Sages and Rabbi Eliezer give different answers precisely on a festival. They agree on Shabbat. For Rabbi Eliezer alone, moving the proposed addition from Shabbat to a festival changes the decision. This inference is confined to additions. -/
namespace Talmud.FestivalAdditionsToAShelter
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "תּוֹלִין", "אֶת", "הַמְשַׁמֶּרֶת", "כול׳.", "תַּנֵּי.", "לֹא", "נֶחְלַק", "רִבִּי", "אֱלִיעֶזֶר", "וַחֲכָמִים", "שֶׁנּוֹטְעִין", "אוֹהֳלִין", "כַּתְּחִילָּה", "בְּיוֹם", "טוֹב.", "וְעַל", "מַה", "נֶחְלְקוּ.", "עַל", "מוֹסִיפִין.", "שֶׁרִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר.", "מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "מוֹסִיפִין", "בַשַּׁבָּת.", "וַחֲכָמִים", "אוֹמְרִים.", "אֵין", "מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בַּשַּׁבָּת.", "וָכָא", "לֹא", "בְתוֹסֶפֶת", "אֲנָן", "קַיָימִין.", "אָמַר", "רִבִּי", "אַבִין", "בַּר", "כַּהֲנָא.", "תִּיפְתָּר", "בִּמְשַׁמֶּרֶת", "חֲדָשָׂה", "שֶׁמַּכְשִׁירָהּ", "לִכְלִי.", "כָּל", "שֶׁכֵּן."]

def addAllowed (eliezer festival : Bool) := eliezer && festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 5 = ["וְעַל", "מַה", "נֶחְלְקוּ.", "עַל", "מוֹסִיפִין."] ∧
     (words.drop 27).take 6 = ["מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "מוֹסִיפִין", "בַשַּׁבָּת."] ∧
     (words.drop 35).take 8 = ["אֵין", "מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בַּשַּׁבָּת."]) ∧
    (addAllowed true f ≠ addAllowed false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 9 = ["שֶׁרִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר.", "מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "מוֹסִיפִין", "בַשַּׁבָּת."] ∧
     (words.drop 33).take 10 = ["וַחֲכָמִים", "אוֹמְרִים.", "אֵין", "מוֹסִיפִין", "בְּיוֹם", "טוֹב", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בַּשַּׁבָּת."]) ∧
    (addAllowed e false ≠ addAllowed e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FestivalAdditionsToAShelter
