import VerifiedTalmud.Catalog
/-! 6:4:4. The festival offering may be eaten for two days, the Pesaḥ only until midnight of the first night. So a festival offering is removed with the Pesaḥ only when it came to the table with it. The first flag marks food that came to the table with the Pesaḥ, the second that one who ate soft cheese wants to eat meat. He must remove the slices of bread. Rabbi Yose in the Jerusalem Talmud is taken to be Rabbi Yose bar Zevida by convention. -/
namespace Talmud.FestivalOfferingAtThePesachTable
open Catalog

def words : List String := ["תַּנֵּי.", "חֲגִיגָה", "הַבָּאָה", "עִם", "הַפֶּסַח", "הָיְתָה", "מִתְבָּעֶרֶת", "עִמּוֹ.", "אִיתָא", "חֲמִי.", "חֲגִיגָה", "נֶאֱכֶלֶת", "לִשְׁנֵי", "יָמִים", "וּפֶסַח", "נֶאֲכַל", "עַד", "חַצּוֹת.", "וְתֵימַר", "הָכֵין.", "בְּעוֹלָה", "עִמּוֹ", "עַל", "שׁוּלְחָנוֹ.", "הַתַּבְשִׁילִין", "הָעוֹלִין", "עִמּוֹ", "עַל", "הַשּׁוּלְחָן", "צְרִיכִין", "לְהִתְבָּעֵר", "עִמּוֹ.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה.", "הָהֵין", "דַּאֲכַל", "חוֹבֶץ", "וּבְדַּעְתֵּיהּ", "מֵיכוֹל", "קוּפָּד", "צָרִיךְ", "מְבַעֲרָה", "פִּיסְתָּה."]

abbrev eatenUntil (pesach : Bool) : Nat := if pesach then 1 else 2
abbrev mustRemove (cameToTable wantsMeat : Bool) : Bool := cameToTable || wantsMeat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 32).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 10).take 8 = ["חֲגִיגָה", "נֶאֱכֶלֶת", "לִשְׁנֵי", "יָמִים", "וּפֶסַח", "נֶאֲכַל", "עַד", "חַצּוֹת."]) ∧
    (eatenUntil false = 2 ∧ eatenUntil true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 37).take 9 = ["הָהֵין", "דַּאֲכַל", "חוֹבֶץ", "וּבְדַּעְתֵּיהּ", "מֵיכוֹל", "קוּפָּד", "צָרִיךְ", "מְבַעֲרָה", "פִּיסְתָּה."]) ∧
    (mustRemove t true = true ∧ mustRemove false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FestivalOfferingAtThePesachTable
