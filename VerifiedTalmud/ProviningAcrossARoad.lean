import VerifiedTalmud.Catalog
/-! 1:1:1. The first flag marks growth entirely from his own land, the second a private or public road in between, the third Rebbi Jehudah’s view. The first tanna says he does not bring; Rebbi Jehudah says he brings. The flags are as before. “The first fruits of your land” requires all the growth to come from his own land. -/
namespace Talmud.ProviningAcrossARoad
open Catalog

def words : List String := ["משנה:", "יֵשׁ", "מְבִיאִין", "בִּיכּוּרִין", "וְקוֹרִין.", "מְבִיאִין", "וְלֹא", "קוֹרִין.", "וְיֵשׁ", "שֶׁאֵינָן", "מְבִיאִין.", "אֵלּוּ", "שֶׁאֵינָן", "מְבִיאִין", "הַנּוֹטֵעַ", "בְּתוֹךְ", "שֶׁלּוֹ", "וְהִבְרִיךְ", "בְּתוֹךְ", "שֶׁל", "יָחִיד", "אוֹ", "בְּתוֹךְ", "שֶׁלְרַבִּים.", "וְכֵן", "הַמַּבְרִיךְ", "מִתּוֹךְ", "שֶׁלְיָחִיד", "אוֹ", "מִתּוֹךְ", "שֶׁלְרַבִּים", "לְתוֹךְ", "שֶׁלּוֹ.", "הַנּוֹטֵעַ", "בְּתוֹךְ", "שֶׁלּוֹ", "וְהִבְרִיךְ", "בְּתוֹךְ", "שֶׁלּוֹ", "וְדֶרֶךְ", "הַיָּחִיד", "וְדֶרֶךְ", "הָרַבִּים", "בָּאֶמְצַע", "הֲרֵי", "זֶה", "אֵינוֹ", "מֵבִיא.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מֵבִיא.", "מֵאֵי", "זֶה", "טַעַם", "אֵינוֹ", "מֵבִיא.", "מִשּׁוּם", "שֶׁנֶּאֱמַר", "רֶאשִׁית", "בִּכּוּרֵי", "אַדְמָתְךָ", "תָבִיא", "עַד", "שֶׁיְּהוּ", "כָל", "הַגִּידּוּלִים", "מֵאַדְמָתְךָ."]

abbrev brings (allOwnSoil roadBetween yehudaView : Bool) : Bool := allOwnSoil && (!roadBetween || yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 5 = ["וְדֶרֶךְ", "הַיָּחִיד", "וְדֶרֶךְ", "הָרַבִּים", "בָּאֶמְצַע"]) ∧
    (brings true true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 4 = ["עַד", "שֶׁיְּהוּ", "כָל", "הַגִּידּוּלִים"]) ∧
    (brings false r y = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

end Talmud.ProviningAcrossARoad
