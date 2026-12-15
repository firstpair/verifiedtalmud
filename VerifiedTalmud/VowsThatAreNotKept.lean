import VerifiedTalmud.Catalog
/-! 7:6:3. The first flag marks feeding untithed food, the second vows she does not keep; either is grounds. He can say he cannot live with a woman given to vows, who buries her children; the second flag alone suffices. -/
namespace Talmud.VowsThatAreNotKept
open Catalog

def words : List String := ["מַאֲכִילָתוֹ", "שֶׁאֵינוֹ", "מְעוּשָּׂר", "וּמְשַׁמְּשָׁתוֹ", "נִידָּה", "וְאֵינָהּ", "קוֹצָה", "לוֹ", "חַלָּה", "וְנוֹדֶרֶת", "וְאֵינָהּ", "מְקַיֶימֶת.", "נִיחָא", "כוּלְּהוֹן", "דְּאִית", "לֵהּ", "בְּהוֹן.", "נוֹדֶרֶת", "וְאֵינָהּ", "מְקַיֶימֶת", "מָה", "אִית", "לָהּ", "בְּהָדֵיהּ.", "יְכִיל", "מֵימַר.", "אֵי", "אֶיפְשִׁי", "אִשָּׁה", "נַדְרָנִית", "שֶׁהִיא", "קוֹבֶרֶת", "אֶת", "בָּנֶיהָ.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "יוּדָן.", "בְּעָוֹן", "נְדָרִים", "הַבָּנִים", "מֵתִים.", "דִּכְתִיב", "לַשָּׁוְא", "הִכִּיתִי", "אֶת", "בְּנֵיכֶם."]

abbrev leavesWithoutKetubba (feedsUntithed vowsUnkept : Bool) : Bool := feedsUntithed || vowsUnkept

theorem textualCase (v : Bool) :
    ((words.drop 0).take 3 = ["מַאֲכִילָתוֹ", "שֶׁאֵינוֹ", "מְעוּשָּׂר"]) ∧
    (leavesWithoutKetubba true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f : Bool) :
    ((words.drop 29).take 4 = ["נַדְרָנִית", "שֶׁהִיא", "קוֹבֶרֶת", "אֶת"]) ∧
    (leavesWithoutKetubba f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VowsThatAreNotKept
