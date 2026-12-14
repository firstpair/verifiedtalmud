import VerifiedTalmud.Catalog
/-! 6:4:4. The first flag marks that the money is the Cohen’s; the second that the Israel paid the Cohen his wages. With the Israel’s money only paid wages permit it. The first flag marks giving half; the second marks that the buyer extends credit, which makes it interest. The Amora Rebbi Yose is assumed to be Rebbi Yose bar Zevida, the project’s convention. -/
namespace Talmud.HalfProfitBetweenCohenAndIsrael
open Catalog

def words : List String := ["כֹּהֵן", "שֶׁנָּתַן", "מָעוֹת", "לְיִשְׂרָאֵל", "לִיקַּח", "לוֹ", "בָהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר", "אָמַר", "לוֹ", "הוֹתִירוּ", "אוֹ", "פָּחְתוּ", "שֶׁלִּי", "וְהַמַּעְשְׂרוֹת", "שֶׁלָּךְ", "מוּתָּר.", "יִשְׂרָאֵל", "שֶׁנָּתַן", "מָעוֹת", "לְכֹהֵן", "לִיקַּח", "לוֹ", "בָהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר", "אָמַר", "לוֹ", "הוֹתִירוּ", "אוֹ", "פָּחְתוּ", "שֶׁלִּי", "וְהַמַּעְשְׂרוֹת", "שֶׁלָּךְ", "אִם", "נָתַן", "לוֹ", "שְׂכָרוֹ", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר.", "יִשְׂרָאֵל", "שֶׁהָיָה", "מוֹכֵר", "זֵתִים", "בְּשִׁשִּׁים", "לוֹג", "טְבוּלִים.", "אָמַר", "לוֹ", "תְּנֵם", "לִי", "וַאֲנִי", "נוֹתֵן", "לָךְ", "שִׁשִּׁים", "לוֹג", "מְתוּקָּנִין", "מוּתָּר.", "שִׁשִּׁים", "לוֹג", "טְבוּלִין", "וַאֲנִי", "וְאַתְּ", "חוֹלְקִין", "אֶת", "הַמַּעְשְׂרוֹת", "אָסוּר.", "כְּדִי", "יְהַב", "לָהּ", "כּוּלֵּיהּ", "מוּתָּר.", "כְּדִי", "יְהַב", "לֵיהּ", "פַּלְגָּא", "אָסוּר.", "אָמַר", "רִבִּי", "יוֹסֵי", "כָּאן", "בְּמַרְוִיחַ", "לוֹ.", "וְתַנִּי", "כָּאן", "אִם", "הָיָה", "מַרְוִיחַ", "לוֹ", "אָסוּר", "מִשּׁוּם", "רִבִּית", "וּמִשּׁוּם", "בִּזְיוֹן", "קֳדָשִׁים."]

abbrev permitted (cohenFunds paidWages : Bool) := cohenFunds || paidWages
abbrev halfShareForbidden (half extendsCredit : Bool) := half && extendsCredit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 82).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 37).take 8 = ["אִם", "נָתַן", "לוֹ", "שְׂכָרוֹ", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר."]) ∧
    (permitted false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 82).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "כָּאן", "בְּמַרְוִיחַ"]) ∧
    (halfShareForbidden true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HalfProfitBetweenCohenAndIsrael
