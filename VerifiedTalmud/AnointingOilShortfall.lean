import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:23. Rabbi Yehuda bar Ilai describes the twelve log of Moses’ oil as insufficient even before absorption yet remaining intact.
MODEL: In a deliberately ordinary conservation test let d exceed twelve for the initial demand, a be absorption, x extra supply and r amount left. Use whole log as a hypothetical scale, not a historical estimate.
-/
namespace Talmud.AnointingOilShortfall
open Catalog

def test (v w : Person) (d a x r : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«moses» ∧ (12<d ∧ 12+x=d+a+r)

def attribution23 : List String := ["תַּנֵּי.", "רִבִּי", "יוּדָה", "בֵּירִבִּי", "אִלָּעאי", "אוֹמֵר.", "שֶׁמֶן", "הַמִּשְׁחָה", "שֶׁעָשָׂה", "מֹשֶׁה", "בָהָר", "מַעֲשֵׂה", "נִיסִּים", "נַעֲשׂוּ", "בּוֹ", "מִתְּחִילָּה", "וְעַד", "סוֹף.", "שֶׁמִּתְּחִילָּה", "לֹא", "הָיָה", "בוֹ", "אֶלָּא", "שְׁנֵים", "עָשָׂר", "לוֹג.", "שֶׁנֶּאֱמַר", "וְשֶׁמֶן", "זַיִת", "הִין.", "אִם", "לָסוּךְ", "בּוֹ", "אֶת", "הֶעֵצִים", "לֹא", "הָיוּ", "סָפַק.", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה", "שֶׁהָאוֹר", "בּוֹלֵעַ", "וְהַיּוֹרָה", "בוֹלַעַת", "וְהָעֵצִים", "בּוֹלְעִין.", "מִמֶּנּוּ", "נִמְשְׁחוּ", "הַמִּשְׁכָּן", "וְכָל", "כֵּלָיו.", "הַמִּזְבֵּחַ", "וְכָל", "כֵּלָיו.", "מְנוֹרָה", "וְכָל", "כֵּלֶיהָ.", "כִּיּוֹר", "וְכַנּוֹ.", "מִמֶּנּוּ", "נִמְשְׁחוּ", "אַהֲרֹן", "כֹהֵן", "גָּדוֹל", "וּבָנָיו", "כָּל", "שִׁבְעַת", "יְמֵי", "הַמִּילּוּאִים.", "מִמֶּנּוּ", "נִמְשְׁחוּ", "כֹּהֲנִים", "גְּדוֹלִים", "וּמְלָכִים.", "מֶלֶךְ", "בַּתְּחִילָּה", "טָעוּן", "מְשִׁיחָה.", "מֶלֶךְ", "בֶּן", "מֶלֶךְ", "אֵין", "טָעוּן", "מְשִׁיחָה.", "שֶׁנֶּאֱמַר", "קוּם", "מְשִׁיחֵהוּ", "כִּי", "זֶה", "הוּא.", "זֶה", "טָעוּן", "מְשִׁיחָה", "וְאֵין", "בָּנָיו", "טָעוּן", "מְשִׁיחָה.", "אֲבָל", "כֹּהֵן", "גָּדוֹל", "בֶּן", "כֹּהֵן", "גָּדוֹל", "אֲפִילוּ", "עַד", "עֲשָׂרָה", "דוֹרוֹת", "טָעוּן", "מְשִׁיחָה.", "וְכולּוֹ", "קַיָים", "לְעָתִיד", "לָבוֹא.", "שֶׁנֶּאֱמַר", "שֶׁמֶן", "מִשְׁחַת", "קוֹדֶשׁ", "יִהְיֶה", "זֶה", "לִי", "לְדֹרוֹתֵיכֶם."]

def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((attribution23.drop 63).take 3 = ["אַהֲרֹן", "כֹהֵן", "גָּדוֹל"]) else
  if p = «king-david» then decide ((attribution23.drop 87).take 5 = ["קוּם", "מְשִׁיחֵהוּ", "כִּי", "זֶה", "הוּא."]) else
  if p = «samuel-(prophet)» then decide ((attribution23.drop 87).take 5 = ["קוּם", "מְשִׁיחֵהוּ", "כִּי", "זֶה", "הוּא."]) else
  false

theorem criterion (d a x r : Nat) (q : test «rabbi-yehudah-b-ilai» «moses» d a x r) :
    (participant «aaron» = true ∧
     participant «king-david» = true ∧
     participant «samuel-(prophet)» = true) ∧
    (a+r<x ∧ ¬test «rabbi-yehudah-b-ilai» «moses» d a 0 r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

theorem boundary (d a x r : Nat) (q : test «rabbi-yehudah-b-ilai» «moses» d a x r) :
    (participant «aaron» = true ∧
     participant «king-david» = true ∧
     participant «samuel-(prophet)» = true) ∧
    ((r=12 ↔ x=d+a) ∧ (12≤r → 13+a≤x)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«moses»] at * <;> grind

end Talmud.AnointingOilShortfall
