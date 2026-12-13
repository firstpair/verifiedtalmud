import VerifiedTalmud.Catalog
/-! 8:2:4. The competing formulations and the explanation of the permissive opinion. -/
namespace Talmud.EnhancedWine
open Catalog

def words : List String := ["מַהוּ", "לְפַטֵּם", "יַיִן", "שֶׁל", "שְׁבִיעִית.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "קַל", "מֵהֶן", "שְׁבִיעִית", "שֶׁנִּיתְּנָה", "לְהַדְלָקַת", "הַנֵּר.", "הָדָא", "אָמְרָה", "שֶׁהוּא", "מוּתָּר.", "וְהָתַנֵּי", "אָסוּר.", "אָמַר", "רִבִּי", "אֶלְעָזָר", "דְּרִבִּי", "יְהוּדָה", "הִיא.", "דְּרִבִּי", "יְהוּדָה", "מַתִּיר", "מִפְּנֵי", "שֶׁהוּא", "מַשְׁבִּיחוֹ."]

def reason (reporter teacher : Person) :=
  if reporter = «rabbi-elazar-b-pedat» ∧ teacher = «rabbi-yehudah-b-ilai» then words.drop 23 else []
theorem attribution : (reason «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai»)[1]? = (reason «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai»)[4]? ∧
    ((reason «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai»).drop 4).take 2 = ["יְהוּדָה","מַתִּיר"] := by decide
theorem improvement : (words.drop 17).take 3 = ["מוּתָּר.","וְהָתַנֵּי","אָסוּר."] ∧
    (reason «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai»).drop 6 = ["מִפְּנֵי","שֶׁהוּא","מַשְׁבִּיחוֹ."] := by decide

end Talmud.EnhancedWine
