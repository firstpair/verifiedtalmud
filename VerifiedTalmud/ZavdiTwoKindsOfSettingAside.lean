import VerifiedTalmud.Catalog
/-! 4:1:6. Rabbi Yaakov bar Zavdi cites Rabbi Abbahu. Comparing the two domains, a species lies in different scopes exactly when it is neither a fig nor a grape. Each species covered on Shabbat is covered for tithes. The converse fails for a species outside the named pair. -/
namespace Talmud.ZavdiTwoKindsOfSettingAside
open Catalog

def words : List String := ["אָמַר", "לֵיהּ.", "אֵין", "לָךְ", "אָסוּר", "מִשּׁוּם", "מוּקְצֶה", "אֶלָּא", "תְאֵנִים", "וָעֲנָבִים", "בִּלְבַד.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הָדָא", "דְאַתּ", "אָמַר", "לְעִנְיַין", "שַׁבָּת.", "אֲבָל", "לְעִנְיַין", "מַעֲשְׂרות", "כָּל", "הַדְּבָרִים", "יֵשׁ", "לָהֶן", "מוּקְצֶה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָה", "אָמְרָה", "כֵן.", "בִּגְרוֹגָרוֹת", "מִשֶּׁיָּדוּשׁ.", "וּבִמְגוּרָה", "מִשֶּׁיְּעַגֵּל."]

def scopeTest (tithes fig grape : Bool) := tithes || fig || grape

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 11).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 16).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (f g : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 9 = ["אֵין", "לָךְ", "אָסוּר", "מִשּׁוּם", "מוּקְצֶה", "אֶלָּא", "תְאֵנִים", "וָעֲנָבִים", "בִּלְבַד."] ∧
     (words.drop 18).take 13 = ["הָדָא", "דְאַתּ", "אָמַר", "לְעִנְיַין", "שַׁבָּת.", "אֲבָל", "לְעִנְיַין", "מַעֲשְׂרות", "כָּל", "הַדְּבָרִים", "יֵשׁ", "לָהֶן", "מוּקְצֶה."]) ∧
    (scopeTest false f g ≠ scopeTest true f g ↔ f = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

theorem consequence (f g : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 18).take 13 = ["הָדָא", "דְאַתּ", "אָמַר", "לְעִנְיַין", "שַׁבָּת.", "אֲבָל", "לְעִנְיַין", "מַעֲשְׂרות", "כָּל", "הַדְּבָרִים", "יֵשׁ", "לָהֶן", "מוּקְצֶה."]) ∧
    ((scopeTest false f g = true → scopeTest true f g = true) ∧ scopeTest true false false ≠ scopeTest false false false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.ZavdiTwoKindsOfSettingAside
