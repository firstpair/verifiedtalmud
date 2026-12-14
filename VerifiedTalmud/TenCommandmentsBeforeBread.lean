import VerifiedTalmud.Catalog
/-! 1:6:3. Count the three agricultural prohibitions, the three gifts to the poor, and the four separations: heave, first tithe, second tithe and ḥallah. He spreads out his ten fingers, one for each commandment. Rebbi Isaac is the catalog’s Rabbi Yitzḥak, who appears in the Jerusalem Talmud as Rebbi Isaac. -/
namespace Talmud.TenCommandmentsBeforeBread
open Catalog

def words : List String := ["עֶשֶׂר", "מִצְוֹת", "אָדָם", "עוֹשֶׂה", "עַד", "שֶׁלֹּא", "יֹאכַל", "פְּרוּסָה", "מִשּׁוּם", "לֹא", "תַחֲרוֹשׁ.", "בַּל", "תִּזְרַע", "בַּל", "תַּחְסוֹם.", "לֶקֶט", "שִׁכְחָה", "וּפֵיאָה.", "תְּרוּמָה", "וּמַעֲשֵׂר", "רִאשׁוֹן", "וּמַעֲשֵׂר", "שֵׁינִי", "וְחַלָּה.", "רִבִּי", "יִצְחָק", "כַּידוּ", "אָתֵי", "מֵיסַב", "לְיָדוֹי", "הוּא", "פָשַׁט", "עֲשֵׂרְתֵּי", "אֶצְבְּעָתֵיהּ", "וְאָמַר", "הֲרֵי", "קִיַּימְתִּי", "עֶשֶׂר", "מִצְווֹת."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 24).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (plough poor separations : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 8 = ["עֶשֶׂר", "מִצְוֹת", "אָדָם", "עוֹשֶׂה", "עַד", "שֶׁלֹּא", "יֹאכַל", "פְּרוּסָה"]) ∧
    (plough = 3 → poor = 3 → separations = 4 → plough + poor + separations = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (fingers : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 31).take 8 = ["פָשַׁט", "עֲשֵׂרְתֵּי", "אֶצְבְּעָתֵיהּ", "וְאָמַר", "הֲרֵי", "קִיַּימְתִּי", "עֶשֶׂר", "מִצְווֹת."]) ∧
    (fingers = 10 → fingers = 3 + 3 + 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenCommandmentsBeforeBread
