import VerifiedTalmud.Catalog
/-! 5:2:3. The broad reading reaches all acts. The restriction tests indispensability for expiation in this particular analogy. Both are rites of the offering. The text assigns indispensability to slaughter and denies it for burning the parts. -/
namespace Talmud.IndispensableActsAndThePurificationOffering
open Catalog

def words : List String := ["חַטָּאת", "מְנַיִין.", "וְשׁחַט", "אֹתָהּ", "לְחַטָּאת.", "וּשְׁאָר", "כָּל", "מַעֲשָׂיו", "מְנַיִין.", "וְעָשָׂה", "אֶת", "הָאֶחָד", "חַטָּאת.", "מֵעַתָּה", "אֲפִילוּ", "הֶקְטֵר", "אֵימוֹרִין.", "תַּלְמוּד", "לוֹמַר", "וְשָׁחַט.", "מַה", "שְׁחִיטָה", "מְיוּחֶדֶת", "שֶׁהִיא", "מְעַכֶּבֶת", "אֶת", "הַכַּפָּרָה.", "יָצָאוּ", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁאֵינָן", "מְעַכְּבִין", "אֶת", "הַכַּפָּרָה."]

abbrev included1155 (act essential : Bool) := act && essential

theorem textualCase (a e : Bool) :
    ((words.drop 5).take 15 = ["וּשְׁאָר", "כָּל", "מַעֲשָׂיו", "מְנַיִין.", "וְעָשָׂה", "אֶת", "הָאֶחָד", "חַטָּאת.", "מֵעַתָּה", "אֲפִילוּ", "הֶקְטֵר", "אֵימוֹרִין.", "תַּלְמוּד", "לוֹמַר", "וְשָׁחַט."]) ∧
    (a ≠ included1155 a e ↔ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence  :
    ((words.drop 20).take 14 = ["מַה", "שְׁחִיטָה", "מְיוּחֶדֶת", "שֶׁהִיא", "מְעַכֶּבֶת", "אֶת", "הַכַּפָּרָה.", "יָצָאוּ", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁאֵינָן", "מְעַכְּבִין", "אֶת", "הַכַּפָּרָה."]) ∧
    (included1155 true true = true ∧ included1155 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndispensableActsAndThePurificationOffering
