import VerifiedTalmud.Catalog
/-! 7:5:2–3. Record the ruling reported in the name of Rabbi Yehoshua ben Levi. No other sage is marked. The flag marks webbing laced over the frame itself. -/
namespace Talmud.BedAndDargesh
open Catalog

def paragraph2 : List String := ["הלכה:", "הַנּוֹדֵר", "מִן", "הַמִּיטָּה", "כול׳.", "תַּנֵּי.", "דַּרְגֵּשׁ", "נִזְקֶפֶת", "וְאֵינָהּ", "נִיקֶּפֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "שׁוֹמֵט", "קלונטרין", "שֶׁלָּהּ", "וְדַייוֹ.", "רִבִּי", "יוֹסָה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "אִיסִי.", "מִיטָּה", "שֶׁנִּקְלִיטֶיהָ", "עוֹלִין", "וְיוֹרְדִין", "בּוֹ", "שׁוֹמְטוֹ", "וְדַיּוֹ."]
def paragraph3 : List String := ["אֵי", "זוֹ", "הִיא", "מִיטָּה", "וְאֵי", "זֶהוּ", "דַרְגֵּשׁ.", "אָמַר", "רִבִּי", "יִרְמְיָה", "כָּל", "שֶׁמְּסָרְגִין", "עַל", "גּוּפָהּ", "זוֹ", "הִיא", "הַמִּיטָּה.", "וְשֶׁאֵין", "מְסָרְגִין", "עַל", "גּוּפָהּ", "זֶהוּ", "דַרְגֵּשׁ.", "וְהָא", "תַנִּינָן", "מִיטָּה", "וָעֲרִיסָה", "מִשֶּׁיִּשּׁוֹפָם", "בְּעוֹר", "הַדָּג.", "וּמְסוּרָג", "עַל", "גּוּפָהּ", "לְאֵי", "זֶה", "דָבָר", "הוּא", "שָׁפָהּ.", "אָמַר", "רִבִּי", "לְעָזָר", "תִּיפְתָּר", "בְּאִילֵּין", "עַרְסִיָיתָא", "קֵיסַרְיָיתָא", "דְּאִית", "לְהוֹן", "נִיקְבִין."]

def words : List String := paragraph2 ++ paragraph3
abbrev followed (p : Person) : Bool := decide (p = «rabbi-shimon-b-elazar»)
abbrev isBed (wovenOnFrame : Bool) := wovenOnFrame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 28).take 3 = ["שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 23).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 32).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 54).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 85).take 1 = ["לְעָזָר"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 20).take 1 = ["יוֹסָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 5 = ["הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]) ∧
    (followed «rabbi-shimon-b-elazar» = true ∧ ∀ p : Person, followed p = true → p = «rabbi-shimon-b-elazar») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 55).take 7 = ["כָּל", "שֶׁמְּסָרְגִין", "עַל", "גּוּפָהּ", "זוֹ", "הִיא", "הַמִּיטָּה."] ∧
     (words.drop 62).take 6 = ["וְשֶׁאֵין", "מְסָרְגִין", "עַל", "גּוּפָהּ", "זֶהוּ", "דַרְגֵּשׁ."]) ∧
    (isBed w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BedAndDargesh
