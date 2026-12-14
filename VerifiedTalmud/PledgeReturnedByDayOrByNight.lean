import VerifiedTalmud.Catalog
/-! 9:12:3–4. The flags record that a Sabbatical Year may cancel the debt and that the borrower may die, leaving the movables with his heirs. The pledge protects the lender in either case. The first flag says the garment is worn by day, the second that it is now day. A day garment is returned by day and a night garment by night. Rebbi La, who comments on the verse, is the catalog’s Rebbi Ila of the Jerusalem Talmud. -/
namespace Talmud.PledgeReturnedByDayOrByNight
open Catalog

def paragraph3 : List String := ["מִישְׁכְּנוֹ", "וְחָזַר", "וְנָתַן", "לוֹ.", "מִּידַּת", "הַדִּין", "בְּיָדוֹ", "שֶׁיְּהֵא", "גוֹבֶה", "מִנְּכָסִין", "מְשׁוּעֲבָדִין.", "וְאִם", "מַחֲזִיר", "לוֹ", "לְאֵי", "זֶה", "דָבָר", "שֶׁמִּישְׁכֵּנוּ", "הוּא", "מְמַשְׁכְּנוֹ.", "פֵּירַשׁ", "רִבִּי.", "שֶׁמָּא", "תָבוֹא", "שְׁמִיטָּה", "וְיַשְׁמִיט.", "אוֹ", "שֶׁמָּא", "יָמוּת", "הַלָּהּ", "וְנִמְצְאוּ", "הַמִּטַּלְטְלִין", "בְּיַד", "הַיּוֹרְשִׁין."]
def paragraph4 : List String := ["תַּנֵּי.", "חוֹבֵל", "כְּסוּת", "יוֹם", "בַּלַּיְלָה", "וּכְסוּת", "לַיְלָה", "בַיּוֹם.", "מַחֲזִיר", "כְּסוּת", "יוֹם", "בַּיּוֹם", "וּכְסוּת", "לַיְלָה", "בַלַּיְלָה.", "כָּר", "וְסַדִּין", "שֶׁדַּרְכָּן", "לְכַסּוֹת", "בַּלַּיְלָה", "חוֹבְלָן", "בַּיּוֹם", "וּמַחֲזִירָן", "בַּלַּיְלָה.", "קוֹרְדוֹם", "וּמַחֲרֵישָׁה", "שֶׁדַּרְכָּן", "לַעֲשׂוֹת", "בָּהֶן", "מְלָאכָה", "בַיּוֹם", "חוֹבְלָן", "בַּלַּיְלָה", "וּמַחֲזִירָן", "בַּיּוֹם.", "אָמַר", "רִבִּי", "לָא.", "זִימְנִין", "דְּתִיפְתָּר", "הָהֵן", "קְרָא", "לֹא", "תָבוֹא", "עָלָיו", "הַשֶּׁמֶשׁ.", "לָא", "תִדְנַח", "עֲלוֹי", "שִׁמְשָׁא.", "וְזִימְנִין", "דְּתִיפְתָּר", "לָהּ.", "לָא", "תִטְמַע", "עֲלוֹי", "שִׁמְשָׁא.", "דִּכְתִיב", "הָשֵׁב", "תָּשִׁיב", "לוֹ", "אֶת", "הָעֲבוֹט", "כְּבוֹא", "הַשֶּׁמֶשׁ.", "עִם", "מַעֲלֵי", "שִׁמְשָׁא.", "עַד", "בּוֹא", "הַשֶּׁמֶשׁ", "תְּשִׁיבֶנּוּ", "לוֹ.", "עַד", "מִטְמָעֵי", "שִׁמְשָָׁא."]

def words : List String := paragraph3 ++ paragraph4
abbrev pledgeUseful (sabbatical death : Bool) := sabbatical || death
abbrev returnNow (dayGarment isDay : Bool) := dayGarment == isDay

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 20).take 2 = ["פֵּירַשׁ", "רִבִּי."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 69).take 3 = ["אָמַר", "רִבִּי", "לָא."]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 22).take 3 = ["שֶׁמָּא", "תָבוֹא", "שְׁמִיטָּה"]) ∧
    (pledgeUseful s d = true ↔ s = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (g d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 42).take 6 = ["מַחֲזִיר", "כְּסוּת", "יוֹם", "בַּיּוֹם", "וּכְסוּת", "לַיְלָה"]) ∧
    (returnNow g d = true ↔ (g = true ∧ d = true) ∨ (g = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.PledgeReturnedByDayOrByNight
