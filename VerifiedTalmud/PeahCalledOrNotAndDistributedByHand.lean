import VerifiedTalmud.Catalog
/-! 4:1:6–8. The first flag marks that the owner designated the corner as peah, the second that he finished harvesting the entire field. Either way the verse “do not finish off the corner of your field” applies once he finished the field; the designation changes nothing. The owner distributes peah from standing grain by hand (first flag). Rebbi Samuel bar Eudaimon (spelled אבודמא here, אבדומי in the catalog) asks whether the same holds once the field is finished and peah reverts to the sheaves (second flag); the model records the rule for standing grain and marks him as the one who asks about case 1, the sheaves. His question is left unresolved in the text. -/
namespace Talmud.PeahCalledOrNotAndDistributedByHand
open Catalog

def paragraph6 : List String := ["בַּעַל", "הַבַּיִת", "שֶׁקָּרָא", "שֵׁם", "פֵּיאָה", "וְכִילָּה", "קוֹרֵא", "אֲנִי", "עָלָיו", "לֹא", "תְכַלֶּה", "פְּאַת", "שָׂדְךָ", "בְּקֻצְרֶךָ.", "לֹא", "קָרָא", "שֵׁם", "פֵּיאָה", "וְכִילָּה", "קוֹרֵא", "אֲנִי", "עָלָיו", "לֹא", "תְכַלֶּה", "פְּאַת", "שָׂדְךָ", "בְּקֻצְרֶךָ."]
def paragraph7 : List String := ["הִתְנוּ", "בֵּינֵיהֶן", "אֲפִילוּ", "כֵן", "אֵין", "שׁוֹמְעִין", "לוֹ."]
def paragraph8 : List String := ["בַּעַל", "הַבַּיִת", "יְחַלֵּק", "בְּיָדוֹ", "שֶׁלֹּא", "יִרְאֶה", "לְעָנִי", "מוֹדַעְתּוֹ", "וְיַשְׁלִיךְ", "לְפָנָיו.", "רִבִי", "שְמוּאֵל", "בַּר", "אֶבוּדַמָא", "בְּעִי", "כִּילָּה", "אֶת", "שָׂדֵהוּ", "אַתְּ", "אֲמַר", "חָזְרָה", "פֵּיאָה", "לָעוֹמָרִין.", "אֲפִילוּ", "כֵן", "בַּעַל", "הַבַּיִת", "מְחַלֵּק", "בְּיָדוֹ", "שֶׁלֹּא", "יִרְאֶה", "לְעָנִי", "מוֹדַעְתּוֹ", "וְיַשְׁלִיךְ", "לְפָנָיו."]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev transgresses (calledPeah finishedField : Bool) : Bool := finishedField
abbrev handDistribution (standing returnedToSheaves : Bool) : Bool := standing || returnedToSheaves
abbrev askedBy (p : Person) : Nat := if p = «rebbi-samuel-b-eudaimon» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-eudaimon» then decide ((words.drop 44).take 4 = ["רִבִי", "שְמוּאֵל", "בַּר", "אֶבוּדַמָא"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 14).take 13 = ["לֹא", "קָרָא", "שֵׁם", "פֵּיאָה", "וְכִילָּה", "קוֹרֵא", "אֲנִי", "עָלָיו", "לֹא", "תְכַלֶּה", "פְּאַת", "שָׂדְךָ", "בְּקֻצְרֶךָ."]) ∧
    (transgresses c f = transgresses (!c) f ∧ (transgresses c f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence  :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 59).take 8 = ["בַּעַל", "הַבַּיִת", "מְחַלֵּק", "בְּיָדוֹ", "שֶׁלֹּא", "יִרְאֶה", "לְעָנִי", "מוֹדַעְתּוֹ"]) ∧
    (handDistribution true false = true ∧ askedBy «rebbi-samuel-b-eudaimon» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahCalledOrNotAndDistributedByHand
