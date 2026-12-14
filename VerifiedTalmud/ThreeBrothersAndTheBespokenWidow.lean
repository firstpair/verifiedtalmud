import VerifiedTalmud.Catalog
/-! 3:10:1. A widow whom the second brother bespoke and who was then widowed again has the bond of two levirs. The verse “her levir” allows levirate only with one bond. The anonymous mishna: no levirate. He takes either in levirate and performs ḥalîṣah with the other. The Tanna Rabbi Shimon bar Yoḥai is meant. -/
namespace Talmud.ThreeBrothersAndTheBespokenWidow
open Catalog

def words : List String := ["משנה:", "שְׁלֹשָׁה", "אַחִים", "נְשׂוּאִין", "לְשָׁלֹשׁ", "נָשִׁים", "נָכְרִיּוֹת", "וּמֵת", "אֶחָד", "מֵהֶן", "וְעָשָׂה", "בָהּ", "שֵׁינִי", "מַאֲמָר", "וָמֵת", "הֲרֵי", "אֵילּוּ", "חוֹלְצוֹת", "וְלֹא", "מִתְיַיבְּמוֹת", "שֶׁנֶּאֱמַר", "יְבָמָהּ", "יָבוֹא", "עָלֶיהָ.", "שֶׁעָלֶיהָ", "זִיקַת", "יָבָם", "אֶחָד", "וְלֹא", "שֶׁעָלֵיהָ", "זִיקַת", "שְׁנֵי", "יְבָמִין.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "מְיַיבֶּם", "לְאֵי", "זוֹ", "שֶׁיִּרְצֶה", "וְחוֹלֵץ", "לַשְּׁנִיָיה."]

abbrev levirs (bespoken : Bool) : Nat := if bespoken then 2 else 1
abbrev mayMarry (levirCount : Nat) (simeon : Bool) : Bool := levirCount == 1 || simeon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 9 = ["שֶׁעָלֶיהָ", "זִיקַת", "יָבָם", "אֶחָד", "וְלֹא", "שֶׁעָלֵיהָ", "זִיקַת", "שְׁנֵי", "יְבָמִין."]) ∧
    (levirs true = 2 ∧ mayMarry (levirs true) false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 9 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "מְיַיבֶּם", "לְאֵי", "זוֹ", "שֶׁיִּרְצֶה", "וְחוֹלֵץ", "לַשְּׁנִיָיה."]) ∧
    (mayMarry (levirs true) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBrothersAndTheBespokenWidow
