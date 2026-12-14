import VerifiedTalmud.Catalog
/-! 8:6:3. The flags mark spitting and spittle reaching the person or his garments. The Mishnah’s case is spittle that reached him. Shaming without contact, like shaming by words, carries no liability. Rebbi Yose is not linked: several Sages of that name speak in the Jerusalem Talmud and this passage does not say which. -/
namespace Talmud.SpitThatDidNotReach
open Catalog

def words : List String := ["רָקַק", "וְהִגִּיעַ", "בּוֹ", "הָרוֹק.", "עַד", "הֵיכַן", "הִגִּיעַ", "בּוֹ", "הָרוֹק.", "עַד", "גּוּפוֹ", "עַד", "כֵּלָיו.", "אֶלָּא", "רָקַק", "וְלֹא", "הִגִּיעַ", "בּוֹ", "הָרוֹק", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "הָדָא", "אָמְרָה.", "הַמְבַיֵישׁ", "אֶת", "חֲבֵירוֹ", "בִּדְבָרִים", "פָּטוּר."]

abbrev liableForShame (spat reached : Bool) := spat && reached

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["רָקַק", "וְהִגִּיעַ", "בּוֹ", "הָרוֹק."]) ∧
    (liableForShame true true = true ∧ liableForShame s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 25).take 5 = ["הַמְבַיֵישׁ", "אֶת", "חֲבֵירוֹ", "בִּדְבָרִים", "פָּטוּר."]) ∧
    (liableForShame false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpitThatDidNotReach
