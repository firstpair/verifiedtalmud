import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:11. Resh Lakish’s priority account raises the question about Babylonian teachers which Rabbi Simai answers by arrival in the Land.
MODEL: Use an ordered narrative time. Let a be arrival, b revival on arrival and f earliest revival there. Assume priority means f≤b without requiring a strict gap. The homily supplies no dates.
-/
namespace Talmud.ArrivalAndRevival
open Catalog

def test (v w : Person) (a b f : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rebbi-simai» ∧ (b=a ∧ f≤b)

def attribution11 : List String := ["כְּתִיב", "וּנְשָׂאתַנִי", "מִמִּצְרַיִם", "וּקְבַרְתַּנִי", "בִּקְבוּרָתָם.", "יַעֲקֹב", "כָּל", "הֶן", "דְּהוּא", "מַהוּ", "מְנַבֵּי.", "רִבִּי", "לָעְזָר", "אָמַר", "דְּבָרִים", "בְּגַב.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "דְּבָרִים", "בְּגַב.", "רִבִּי", "חֲנִינָא", "אָמַר", "דְּבָרִים", "בְּגַב.", "מַהוּ", "דְּבָרִים", "בְּגַב.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֶתְהַלֵּךְ", "לִפְנֵי", "יי", "בְּאַרְצוֹת", "הַחַיִּים.", "וַהֲלֹא", "אֵין", "אַרְצוֹת", "הַחַיִּים", "אֶלָּא", "צוֹר", "וְקֵיסָרִין", "וַחֲבֵרוֹתֶיהָ.", "תַּמָּן", "כּוּלָּה", "תַּמָּן", "שָׂבַע.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "בַּר", "קַפָּרָא.", "אֶרֶץ", "שֶׁמֵּתֶיהָ", "חַיִּים", "תְּחִילָּה", "לִימוֹת", "הַמָּשִׁיחַ.", "מַה", "טַעְמָא.", "נוֹתֵן", "נְשָׁמָה", "לְעַם", "עָלֶיהָ.", "מֵעַתָּה", "רַבּוֹתֵינוּ", "שֶׁבְּבָבֵל", "הִפְסִידוּ.", "אָמַר", "רִבִּי", "סִימַאי.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מְהַלֵּךְ", "לִפְנֵיהֶן", "אֶל", "הָאָרֶץ", "וְהֵן", "מִתְגַּלְגְּלִין", "כְּנוֹדוֹת.", "וְכֵיוָן", "שֶׁמַּגִּיעִין", "לְאֶרֶץ", "יִשְׂרָאֵל", "נַפְשׁוֹתֵיהֶן", "עִמָּהֶן.", "מַה", "טַעְמָא.", "וְהֵבֵאתִי", "אֶתְכֶם", "אֶל", "אַדְמָתְכֶם", "וְנָתַתִּי", "רוּחִי", "בָּכֶם", "וִחְייתֶם."]

def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((attribution11.drop 5).take 1 = ["יַעֲקֹב"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution11.drop 11).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution11.drop 16).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution11.drop 23).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  if p = «bar-kappara» then decide ((attribution11.drop 58).take 2 = ["בַּר", "קַפָּרָא."]) else
  if p = «isaiah» then decide ((attribution11.drop 68).take 4 = ["נוֹתֵן", "נְשָׁמָה", "לְעַם", "עָלֶיהָ."]) else
  if p = «ezekiel» then decide ((attribution11.drop 101).take 4 = ["וְנָתַתִּי", "רוּחִי", "בָּכֶם", "וִחְייתֶם."]) else
  false

theorem criterion (a b f : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» a b f) :
    (participant «jacob» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «bar-kappara» = true ∧
     participant «isaiah» = true ∧
     participant «ezekiel» = true) ∧
    ((b=f ↔ a≤f) ∧ (f<b ↔ f<a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

theorem boundary (a b f x : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» a b f) :
    (participant «jacob» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «bar-kappara» = true ∧
     participant «isaiah» = true ∧
     participant «ezekiel» = true) ∧
    (test «rabbi-shimon-b-lakish» «rebbi-simai» (a+x) (b+x) f ∧ (b+x-f=b-f+x)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

end Talmud.ArrivalAndRevival
