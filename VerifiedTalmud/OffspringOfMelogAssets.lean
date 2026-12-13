import VerifiedTalmud.Catalog
/-! 7:1:5. In the two classes of melog assets described, the allocation of offspring differs between Rav and Shmuel precisely for livestock. The comparison with Ḥananya places Rabbi Yoḥanan and Shmuel together on both classes. Among the two, only livestock can distinguish their view from Rav’s. -/
namespace Talmud.OffspringOfMelogAssets
open Catalog

def words : List String := ["וְולַד", "בְּהֵמַת", "מְלוֹג", "לְבַעַל.", "וְולַד", "שִׁפְחַת", "מְלוֹג", "לָאִשָּׁה.", "חֲנַנְיָה", "בֶּן", "אֲחִי", "יְהוֹשֻׁעַ", "אָמַר.", "וְולַד", "בְּהֵמַת", "מְלוֹג", "כִּוְולַד", "שִׁפְחַת", "מְלוֹג.", "רִבִּי", "לָעְזָר", "אָמַר", "לַחֲבֵרָיָיא.", "הֲווֹן", "יָדְעִין", "דּוּ", "רִבִּי", "יוֹחָנָן", "כַּחֲנַנְיָה", "בֶּן", "אֲחִי", "יְהוֹשֻׁעַ.", "רַב", "וּשְׁמוּאֵל.", "רַב", "כְּרַבָּנִן", "וּשְׁמוּאֵל", "כַּחֲנַנְיָה", "בֶּן", "אֲחִי", "יְהוֹשֻׁעַ.", "מָתִיב", "שְׁמוּאֵל", "לְרַב.", "עַל", "דַּעְתָּךְ", "דְּאַתְּ", "אָמַר", "מִשֶּׁלָּאִשָּׁה", "הֵן.", "מֵעַתָּה", "לֹא", "יִטּוֹל", "הַבְּכוֹר", "פִּי", "שְׁנַיִם.", "הַגַּע", "עַצְמָךְ", "שֶׁהִכְנִיסָתָן", "קְטַנִּים", "וְגָדְלוּ", "הֲרֵי", "הֵן", "שֶׁלָּאִשָּׁה", "הֵן.", "וְאַתְּ", "מוֹדֶה", "לִי", "שֶׁהַבְּכוֹר", "נוֹטֵל", "פִּי", "שְׁנַיִם."]

def toWife (p : Person) (animal : Bool) := !animal || decide (p = «rabbi-yochanan-b-napacha» ∨ p = «shmuel-(amora)»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav» then decide ((words.drop 34).take 2 = ["רַב", "כְּרַבָּנִן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 2 = ["וּשְׁמוּאֵל", "כַּחֲנַנְיָה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 8 = ["וְולַד", "בְּהֵמַת", "מְלוֹג", "לְבַעַל.", "וְולַד", "שִׁפְחַת", "מְלוֹג", "לָאִשָּׁה."] ∧
     (words.drop 34).take 7 = ["רַב", "כְּרַבָּנִן", "וּשְׁמוּאֵל", "כַּחֲנַנְיָה", "בֶּן", "אֲחִי", "יְהוֹשֻׁעַ."]) ∧
    (toWife «rav» a ≠ toWife «shmuel-(amora)» a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 6 = ["רִבִּי", "יוֹחָנָן", "כַּחֲנַנְיָה", "בֶּן", "אֲחִי", "יְהוֹשֻׁעַ."] ∧
     (words.drop 13).take 6 = ["וְולַד", "בְּהֵמַת", "מְלוֹג", "כִּוְולַד", "שִׁפְחַת", "מְלוֹג."]) ∧
    (toWife «rabbi-yochanan-b-napacha» a = toWife «shmuel-(amora)» a ∧ (toWife «rabbi-yochanan-b-napacha» a = toWife «rav» a ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OffspringOfMelogAssets
