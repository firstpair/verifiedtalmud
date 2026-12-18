import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:9:2. Rabbi Eleazar and Rabbi Yose bar Hanina require the sacrificial conclusion before the period for the son begins when the first count is complete.
MODEL: Assume the first count ends at c, the concluding rite follows after r, and the son’s birth occurs at b. Model just the two lower bounds on any proposed start t.
-/
namespace Talmud.NazirSacrificeDelay
open Catalog

def test (v w : Person) (c r b t : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-yose-b-chanina» ∧ (b≤t ∧ c+r≤t)

def attribution2 : List String := ["הלכה:", "הֲרֵינִי", "נָזִיר", "וְנָזִיר", "כְּשֶׁיִּהְיֶה", "לִי", "בֶן", "כול׳.", "רִבִּי", "יוֹסֵי", "בָעֵי.", "אָמַר.", "הֲרֵינִי", "נָזִיר", "לִשְׁלֹשִׁים", "יוֹם", "אֵילּוּ", "וְלִשְׁלֹשִׁים", "יוֹם", "אֵילּוּ.", "אָמַר", "רִבִּי", "זְעִירָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "וְלֹא", "מַתְנִיתָא", "הִיא.", "מַנִּיחַ", "אֶת", "שֶׁלּוֹ", "וּמוֹנֶה", "אֶת", "שֶׁלִּבְנוֹ.", "לֹא", "אֲפִילוּ", "אִשְׁתּוֹ", "יוֹשֶׁבֶת", "עַל", "הַמַּשְׁבֵּר.", "אָמַר", "לֵיהּ.", "נְזִירוּתוֹ", "לִנְזִירוּת", "בְּנוֹ", "לֹא", "דַמְיָא.", "אֶלָּא", "אָמַר.", "הֲרֵינִי", "נָזִיר", "מִכְּבָר", "וְנָזִיר", "לְאַחַר", "עֶשְׂרִים", "יוֹם.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "תְּרֵיהוֹן", "אָמְרִין.", "הִשְׁלִים", "נְזִירוּתוֹ", "לְעוֹלָם", "אֵין", "נְזִירוּת", "בְּנוֹ", "חָלָה", "עָלָיו", "עַד", "שֶׁתְּהֵא", "קָרְבַּן", "מְגַלֵּחַ.", "נָזִיר", "שֶׁנִּיטְמָא.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "תַּמָּן", "הוּא", "אָמַר.", "טָמֵא", "מֵת", "שֶׁנָּזַר", "שְׁבִיעִי", "שֶׁלּוֹ", "עוֹלֶה", "מִן", "הַמִּינְיָין.", "נָזִיר", "שֶׁנִּיטְמָא", "אֵין", "שְׁבִיעִי", "שֶׁלּוֹ", "עוֹלֶה", "מִן", "הַמִּינְיָין.", "וָכָא", "לֹא", "כְטָמֵא", "מֵת", "שֶׁנָּזַר", "הוּא.", "וְלֹא", "טָמֵא", "מֵת", "שֶׁנָּזַר", "שְׁבִיעִי", "שֶׁלּוֹ", "עוֹלֶה", "מִן", "הַמִּינְיָין.", "שֶׁהוּא", "זָקוּק", "לוֹ", "לְהָבִיא", "קָרְבָּן", "טוּמְאָה.", "וְלֹא", "נָזִיר", "שֶׁנִּיטְמָא", "אֵין", "שְׁבִיעִי", "שֶׁלּוֹ", "עוֹלֶה", "לוֹ", "מִן", "הַמִּינְיָין.", "שֶׁאֵינוֹ", "זָקוּק", "לְהָבִיא", "קָרְבָּן", "טוּמְאָה.", "וָכָא", "הוֹאִיל", "וְהוּא", "זָקוּק", "לְהָבִיא", "קָרְבָּן", "טוּמְאָה", "הַשְּׁבִיעִי", "שֶׁלּוֹ", "עוֹלֶה", "מִן", "הַמִּינְיָין."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution2.drop 20).take 4 = ["אָמַר", "רִבִּי", "זְעִירָא", "קוֹמֵי"]) else
  false

theorem criterion (c r b t : Nat) (q : c≤t) :
    (participant «rav-zera» = true) ∧
    (test «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» c r b t ↔ b≤t ∧ r≤t-c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (c r b : Nat) :
    (participant «rav-zera» = true) ∧
    (test «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» c r b (max c b) ↔ r=0 ∨ c+r≤b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.NazirSacrificeDelay
