import VerifiedTalmud.Catalog
/-! 1:1:24–25. Two fingers. The model takes the width of a finger as a parameter. Plain Rabbi Yehoshua in a baraita is taken to be Rabbi Yehoshua ben Ḥananya; Rabbi Ḥanina, Rabbi Aḥa and Rabbi Ḥanna of the same paragraph are not linked. The flags mark an ordinary tent and the passage of time. A tent’s ropes slacken with time, but the sky, stretched like a tent, stays strong; Rabbi Shimon ben Lakish says the same of a cast mirror that never rusts. -/
namespace Talmud.SkiesLikeACastMirror
open Catalog

def paragraph24 : List String := ["תַּנִּי", "בְּשֶׁם", "רִבִּי", "יְהוֹשֻׁעַ", "עוֹבְיוֹ", "שֶׁל", "רָקִיעַ", "כִשְׁתֵּי", "אֶצְבָּעַיִּים.", "מִילְּתֵיהּ", "דְּרִבִּי", "חֲנִינָא", "פְּלִיגָא", "דְּאָמַר", "רִבִּי", "אָחָא", "בְּשֶׁם", "רִבִּי", "חֲנִנָא", "תַּרְקִיעַ", "עִמּוֹ", "לִשְׁחָקִים", "חֲזָקִים", "כִּרְאִי", "מוּצָק.", "תַּרְקִיעַ", "מְלַמֵּד", "שֶׁהֵן", "עֲשׂוּיִּין", "כְּטָס.", "יָכוֹל", "שֶׁאֵינָן", "בְּרִיאִין", "תַּלְמוּד", "לוֹמַר", "חֲזָקִים.", "יָכוֹל", "שֶׁהֵן", "נִתְרָפִין", "תַּלְמוּד", "לוֹמַר", "כִּרְאִי", "מוּצָק.", "בְּכָל", "שָׁעָה", "וְשָׁעָה", "נִרְאִין", "מוּצָקִים."]
def paragraph25 : List String := ["רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בְּנוֹהֵג", "שֶׁבְּעוֹלָם", "אָדָם", "מוֹתֵחַ", "אוֹהֶל", "עַל", "יְדֵי", "[שָׁהוּת", "רָפָה].", "בְּרַם", "הָכָא", "וַיִּמְתָּחֵם", "כְּאֹהֶל", "לָשֶׁבֶת.", "וּכְתִיב", "חֲזָקִים.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "בְּנוֹהֵג", "שֶׁבְּעוֹלָם", "אָדָם", "נוֹסֵךְ", "כֵּלִים", "עַל", "יְדֵי", "שָׁהוּת", "הוּא", "מַעֲלֶה", "חֲלוּדָה", "בְּרַם", "הָכָא", "כִּרְאִי", "מוּצָק.", "בְּכָל", "שָׁעָה", "וְשָׁעָה", "הֵן", "נִרְאִין", "כִּשְׁעַת", "יְצִיקָתָן.", "רִבִּי", "עֲזַרְיָה", "אָמַר", "עַל", "הָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וַיְּכוּלּוּ", "הַשָּׁמַיִם", "וְהָאָרֶץ", "וְכָל", "צְבָאָם.", "וַיְּכַל", "אֱלֹהִים", "בַּיּוֹם", "הַשְּׁבִיעִי.", "וַיְּבָרֶךְ", "אֱלֹהִים", "אֶת", "יוֹם", "הַשְּׁבִיעִי.", "מַה", "כְתִיב", "בַּתְרֵיהּ", "אֵלֶּה", "תּוֹלְדוֹת", "הַשָּׁמַיִם.", "וְכִי", "מַה", "עִנְיָן", "זֶה", "אֵצֶל", "זֶה.", "אֶלָּא", "יוֹם", "נִכְנַס", "וְיוֹם", "יוֹצֵא.", "שַׁבָּת", "נִכְנַס", "שַׁבָּת", "יוֹצֵא.", "חוֹדֶשׁ", "נִכְנַס", "חוֹדֶשׁ", "יוֹצֵא.", "שָנָה", "נִכְנַס", "שָנָה", "יוֹצְאָה.", "וּכְתִיב", "אֵלֶּה", "תּוֹלְדוֹת", "הַשָּׁמַיִם", "וְהָאָרֶץ", "בְּהִבָּרְאָם", "בְּיוֹם", "עֲשׂוֹת", "יי", "אֱלֹהִים", "אֶרֶץ", "וְשָׁמָיִם."]

def words : List String := paragraph24 ++ paragraph25
abbrev thickness (fingerWidth : Nat) : Nat := 2 * fingerWidth
abbrev loosens (ordinaryTent overTime : Bool) := ordinaryTent && overTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 54).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 73).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר"]) else
  if p = «rebbi-azariah» then decide ((words.drop 100).take 2 = ["רִבִּי", "עֲזַרְיָה"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-azariah» = true ∧
     (words.drop 4).take 5 = ["עוֹבְיוֹ", "שֶׁל", "רָקִיעַ", "כִשְׁתֵּי", "אֶצְבָּעַיִּים."]) ∧
    (thickness f = f + f ∧ thickness 1 = 2) := by
  refine ⟨by decide, ?_⟩
  unfold thickness
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-azariah» = true ∧
     (words.drop 57).take 5 = ["בְּנוֹהֵג", "שֶׁבְּעוֹלָם", "אָדָם", "מוֹתֵחַ", "אוֹהֶל"]) ∧
    (loosens true true = true ∧ loosens false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SkiesLikeACastMirror
