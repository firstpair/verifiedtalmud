import VerifiedTalmud.Catalog
/-! 2:2:2. First flag: the one anointing himself is a priest; second: an Israelite child touches the oil on his body. The baraita lets the priest anoint and roll the child without concern, so the child does not change the ruling. Anointing counts as drinking only by rabbinic rule, so a non-priest may not anoint with heave oil; here, Rebbi Joḥanan says, the rabbinic rule was answered with the Torah’s leniency for the priest. -/
namespace Talmud.PriestRollsHisGrandsonInOil
open Catalog

def words : List String := ["הלכה:", "מַה", "הֵיקִילוּ", "בִּתְרוּמָה.", "כְּהָדָא", "דְתַנֵּי", "סָךְ", "הוּא", "כֹהֵן", "שֶׁמֶן", "שֶׁלְתְּרוּמָה", "וּמֵבִיא", "בֶּן", "בִּתּוֹ", "שֶׁל", "יִשְׂרָאֵל", "וּמְעַגְּלוֹ", "עַל", "גַּבֵּי", "מֵיעָיו", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "אָמַר", "רִבִּי", "יוֹחָנָן", "כָּאן", "הֵשִׁיבוּ", "דִבְרֵי", "סוֹפְרִים", "לְדִבְרֵי", "תוֹרָה."]

abbrev mayAnoint (priest israeliteChild : Bool) : Bool := priest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 9 = ["וּמֵבִיא", "בֶּן", "בִּתּוֹ", "שֶׁל", "יִשְׂרָאֵל", "וּמְעַגְּלוֹ", "עַל", "גַּבֵּי", "מֵיעָיו"]) ∧
    (mayAnoint true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 8 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "כָּאן", "הֵשִׁיבוּ", "דִבְרֵי", "סוֹפְרִים", "לְדִבְרֵי"]) ∧
    (mayAnoint false c = false ∧ mayAnoint true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PriestRollsHisGrandsonInOil
