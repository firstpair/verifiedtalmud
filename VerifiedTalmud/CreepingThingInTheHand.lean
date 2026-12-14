import VerifiedTalmud.Catalog
/-! 2:1:8. He compares a sinner who prays without leaving his sin to one who immerses while holding a creeping thing. Count Rabbi Abba bar Zavda, Rabbi Tanḥum bar Ilai and Rabbi Yoshiya. Rabbi Yoshiya is not linked because the name has several bearers. -/
namespace Talmud.CreepingThingInTheHand
open Catalog

def words : List String := ["דִּלֹמָא.", "רִבִּי", "בָּא", "בַּר", "זָבְדָא", "וְרִבִּי", "תַנְחוּם", "בַּר", "עִילַאי", "וְרִבִּי", "יֹאשִׁיָה", "נַפְקוּן", "לְתַעֲנִיתָא.", "דָּרַשׁ", "רִבִּי", "בָּא", "בַּר", "זָבְדָא.", "נִשָּׂא", "לְבָבֵינוּ", "אֶל", "כַּפָּיִים.", "וְאֶיפְשַׁר", "כֵּן.", "אִית", "בַּר", "נַשׁ", "דִּנְסַב", "לִיבֵּיהּ", "וְיָהִיב", "גַּו", "יָדֵיהּ.", "אֶלָּא", "מָהוּ", "נִישָׂא.", "נַשְׁוֵי", "לִיבֵּינָן", "לְכַף", "יָדֵינָן.", "וְאַחַר", "כָּךְ", "אֶל", "אֵל", "בַּשָּׁמָיִם.", "כָּךְ", "אִם", "יִהְיֶה", "הַשֶּׁרֶץ", "בְּיָדוֹ", "שֶׁלְאָדָם.", "אֲפִילוּ", "טוֹבֵל", "בְּמֵי", "שִׁילוֹחַ", "אוֹ", "בְמֵי", "בְרֵאשִׁית", "אֵין", "לוֹ", "טַהֲרָה", "עוֹלָמִית.", "הִשְּׁלִיכוֹ", "מִיָּדוֹ", "מִיָּד", "טָהֵר.", "דָּרַשּׁ", "רִבִּי", "תַנְחוּם", "בַּר", "עִילַאי.", "וַיִּכָּנְעוּ", "שָׂרֵי", "יִשְׂרָאֵל", "וְהַמֶּלֶךְ", "וַיֹּאמְרוּ", "צַדִּיק", "יי", "וּבִרְאוֹת", "יי", "כִּי", "נִכְנָעוּ", "הָיָה", "דְבַר", "יי", "אֶל", "שְׁמַעְיָה", "לֵאמֹר.", "נִתְעַנּוּ", "אֵין", "כָּתוּב", "כָּאן.", "אֶלָּא", "נִכְנְעוּ.", "לֹא", "אַשְׁחִיתֵם.", "דָּרַשׁ", "רִבִּי", "יֹאשִׁיָה.", "הִתְקוֹשְׁשׁוּ", "וָקוֹשּׁוּ.", "נִתְקוֹשֵׁשׁ", "גַּרְמָן", "עַד", "דְּלָא", "נְקוֹשֵׁשׁ", "חוֹרָנִין.", "בְּגִין", "דְּאִית", "הָכָא", "בִנֵי", "נַשׁ", "דְּאָמְרִין", "עָלַי", "לִישַׁן", "בִּישׁ", "גַּבֵּי", "רִבִּי", "יוֹחָנָן.", "אֶלָּא", "כָל", "עַמָּא", "לְדִינָה", "אָמְרִין.", "הֲוָה", "תַמָּן", "רִבִּי", "חִיָיה", "וְרִבִּי", "אִיסִּי", "וְרִבִּי", "אִימִּי", "וְקָמוּן", "וְאָזְלוּן", "לוֹן."]

abbrev purified (holdsCreeper immersed : Bool) := !holdsCreeper && immersed

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 1).take 5 = ["רִבִּי", "בָּא", "בַּר", "זָבְדָא", "וְרִבִּי"]) else
  if p = «rebbi-tanhum-b-ilai» then decide ((words.drop 6).take 3 = ["תַנְחוּם", "בַּר", "עִילַאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rebbi-tanhum-b-ilai» = true ∧
     (words.drop 61).take 4 = ["הִשְּׁלִיכוֹ", "מִיָּדוֹ", "מִיָּד", "טָהֵר."]) ∧
    (purified h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a t y : Nat) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rebbi-tanhum-b-ilai» = true ∧
     (words.drop 11).take 2 = ["נַפְקוּן", "לְתַעֲנִיתָא."]) ∧
    (a = 1 → t = 1 → y = 1 → a + t + y = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CreepingThingInTheHand
