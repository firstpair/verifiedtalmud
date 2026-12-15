import VerifiedTalmud.Catalog
/-! 1:1:31. Until dawn. The flags mark that one read and that it was before dawn. The Yerushalmi says Rabban Gamliel follows Rebbi Simeon (a baraita, so Rabbi Shimon bar Yoḥai). By Rebbi Simeon, the reading before dawn counts for the night and the one after dawn for the day: two obligations met. The paragraph also cites Rebbi Zeïra, brother of Rav Ḥiyya bar Ashi (spelled אשיא here), on those who read too early with the men of the watch; Rebbi Zeïra is not named because the catalog entry is the Amora. -/
namespace Talmud.RabbanGamlielLikeRebbiSimeon
open Catalog

def words : List String := ["פיסקא.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר.", "אַתְיָא", "דְּרַבָּן", "גַּמְלִיאֵל", "כְּרִבִּי", "שִׁמְעוֹן", "דְּתַנִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "פְּעָמִים", "שֶּׁאָדָם", "קוֹרֵא", "אֶת", "שְׁמַע", "אַחַת", "לִפְנֵי", "עַמּוּד", "הַשַּׁחַר", "וְאַחַת", "לְאַחַר", "עַמּוּד", "הַשַּׁחַר", "וְנִמְצָא", "יוֹצֵא", "יְדֵי", "חוֹבָתוֹ", "שֶׁל", "יוֹם", "וְשֶׂל", "לַיְלָה.", "הָא", "רַבָּן", "גַּמְלִיאֵל", "כְּרַבִּי", "שִׁמְעוֹן", "בְּעַרְבִית", "אַף", "בְּשַׁחֲרִית", "כֵּן.", "אוֹ", "יְהֵא", "בָהּ", "כַּיִי", "דָּמַר", "רִבִּי", "זְעִירָא", "תַּנָּאֵי", "אַחֲוֹי", "דְּרַב", "חִיָיא", "בַּר", "אַשִּׁיא", "וּדְרַב", "אַבַּא", "בַּר", "חָנָה", "הַקּוֹרֵא", "עִם", "אַנְשֵׁי", "מִשְׁמָר", "לֹא", "יָצָא", "כִּי", "מַשְׁכִּימִין", "הָיוּ."]

abbrev nightValid (read beforeDawn : Bool) : Bool := read && beforeDawn
abbrev obligations (beforeDawn afterDawn : Bool) : Nat := (if beforeDawn then 1 else 0) + (if afterDawn then 1 else 0)
abbrev ruler : Person := «rabban-gamliel»
abbrev parallel : Person := «shimon-bar-yochai»
abbrev brotherOf : Person := «rav-chiya-b-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 56).take 4 = ["דְּרַב", "חִיָיא", "בַּר", "אַשִּׁיא"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 1).take 7 = ["רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "עַד", "שֶׁיַּעֲלֶה", "עַמּוּד", "הַשַּׁחַר."]) ∧
    (ruler = «rabban-gamliel» ∧ parallel = «shimon-bar-yochai» ∧ nightValid true true = true ∧ nightValid true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 26).take 4 = ["וְאַחַת", "לְאַחַר", "עַמּוּד", "הַשַּׁחַר"]) ∧
    (obligations true true = 2 ∧ obligations true false = 1 ∧ brotherOf = «rav-chiya-b-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbanGamlielLikeRebbiSimeon
