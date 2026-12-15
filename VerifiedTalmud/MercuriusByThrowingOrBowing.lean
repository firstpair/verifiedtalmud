import VerifiedTalmud.Catalog
/-! 4:1:4. The first flag marks throwing a stone, the second bowing. Its customary worship is throwing. The flags are as before. Rebbi Yose holds that it is called Mercurius essentially through bowing, so bowing is worship too. The project identifies the Jerusalem Talmud’s Rebbi Yose with rabbi-yose-b-zevida; this identification is assumed. -/
namespace Talmud.MercuriusByThrowingOrBowing
open Catalog

def words : List String := ["אֵי", "זוֹ", "הִיא", "מֶרְקוּלִיס.", "כָּל", "שֶׁהוּא", "סָג", "אֶת", "הַיָּם", "וְאֶת", "הַדְּרָכִים.", "הִילְכַת", "מֶרְקוּלִיס", "בִּזְרִיקָה.", "הִשְׁתַּחֲוֶה", "לָהּ", "מָהוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כָּל", "עַצְמוֹ", "אֵינוֹ", "קָרוּי", "מֶרְקוּלִיס", "אֶלָּא", "בְהִשְׁתַּחֲוָיָה.", "וְאֶבֶן", "מַשְׂכִּית", "לֹא", "תִתְּנוּ", "בְּאַרְצְכֶם", "לְהִשְׁתַּחֲוֹת", "עָלֶיהָ.", "יָכוֹל", "לֹא", "יִתֵּן", "שְׁנֵי", "אֲבָנִים", "זוֹ", "עַל", "גַּב", "זוֹ", "וְיִתֵּן", "קוּפָּתוֹ", "עֲלֵיהֶם.", "תַּלְמוּד", "לוֹמַר", "לְהִשְׁתַּחֲוֹת", "עָלֶיהָ.", "עָלֶיהָ", "אֵי", "אַתָּה", "מִשְׁתַּחֲוֶה.", "אֲבָל", "נוֹתֵן", "אַתְּ", "אֶת", "קוּפָּתָךְ", "עָלֶיהָ.", "עָלֶיהָ", "אֵי", "אַתָּה", "מִשְׁתַּחֲוֶה.", "מִשְׁתַּחֲוֶה", "אַתָּה", "עַל", "אַבְנֵי", "בֵית", "הַמִּקְדָּשׁ."]

abbrev isMercuriusWorship (throwing bowing : Bool) : Bool := throwing || bowing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 17).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 11).take 2 = ["הִילְכַת", "מֶרְקוּלִיס"]) ∧
    (isMercuriusWorship true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 20).take 6 = ["כָּל", "עַצְמוֹ", "אֵינוֹ", "קָרוּי", "מֶרְקוּלִיס", "אֶלָּא"]) ∧
    (isMercuriusWorship t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MercuriusByThrowingOrBowing
