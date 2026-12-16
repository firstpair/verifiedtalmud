import VerifiedTalmud.Catalog
/-! 10:1:1–2. The first field compares the ordinary inherited case with the stated exception for mortgageable property. The second field records the return required for a cow or garment left to the children. The teaching is then applied to robbery. -/
namespace Talmud.WhatRemainsWithTheChildren
open Catalog

def paragraph1 : List String := ["משנה:", "הַגּוֹזֵל", "וּמַאֲכִיל", "אֶת", "בָּנָיו", "וּמַנִּיחַ", "לִפְנֵיהֶן", "פְּטוּרִין", "מִלְּשַׁלֵּם.", "אִם", "הָיָה", "דָבָר", "שֶׁיֵּשׁ", "בּוֹ", "אַחֵרָיוּת", "נְכָסִים", "חַיָיבִין", "לְשַׁלֵּם.", "אֵין", "פּוֹרְטִין", "לֹא", "מִתֵּיבַת", "הַמּוֹכְסִין", "וְלֹא", "מִכִּיס", "שֶׁל", "גַּבָּאִין", "וְאֵין", "נוֹטְלִין", "מֵהֶם", "צְדָקָה", "אֲבָל", "נוֹטֵל", "הוּא", "מִתּוֹךְ", "בֵּיתוֹ", "אוֹ", "מִן", "הַשּׁוּק."]
def paragraph2 : List String := ["הלכה:", "הַגּוֹזֵל", "וּמַאֲכִיל", "אֶת", "בָּנָיו", "כול׳.", "תַּנֵּי.", "יִשְׂרָאֵל", "שֶׁלּוֹוֶה", "בְרִיבִּית", "וְעָשָׂה", "תְשׁוּבָה", "חַיָיב", "לְהַחֲזִיר.", "מֵת", "וְהִנִּיחַ", "לִפְנֵי", "בָנָיו", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "יָכִין", "וְצַדִּיק", "יִלְבָּשׁ.", "הִנִּיחַ", "לִפְנֵיהֶן", "פָּרָה", "אוֹ", "טַלִּית", "חַיָיבִין", "לְהַחֲזִיר.", "אֲזַל", "תְּנַיָיהּ", "לִגְזֵילָיָיא."]

def words : List String := paragraph1 ++ paragraph2
abbrev cases499 (secured identifiable : Bool) := (secured,identifiable)

theorem textualCase (s i : Bool) :
    ((words.drop 1).take 8 = ["הַגּוֹזֵל", "וּמַאֲכִיל", "אֶת", "בָּנָיו", "וּמַנִּיחַ", "לִפְנֵיהֶן", "פְּטוּרִין", "מִלְּשַׁלֵּם."] ∧
     (words.drop 9).take 9 = ["אִם", "הָיָה", "דָבָר", "שֶׁיֵּשׁ", "בּוֹ", "אַחֵרָיוּת", "נְכָסִים", "חַיָיבִין", "לְשַׁלֵּם."]) ∧
    ((cases499 s i).1 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence  :
    ((words.drop 46).take 7 = ["יִשְׂרָאֵל", "שֶׁלּוֹוֶה", "בְרִיבִּית", "וְעָשָׂה", "תְשׁוּבָה", "חַיָיב", "לְהַחֲזִיר."] ∧
     (words.drop 63).take 7 = ["הִנִּיחַ", "לִפְנֵיהֶן", "פָּרָה", "אוֹ", "טַלִּית", "חַיָיבִין", "לְהַחֲזִיר."]) ∧
    ((cases499 false true).2 = true ∧ (cases499 false false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatRemainsWithTheChildren
