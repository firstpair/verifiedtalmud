import VerifiedTalmud.Catalog
/-! 5:1:4. Rabbi Zeira’s report from Rabbi Abbahu turns on Rabbi’s permission for imports. Rabbi Mana’s calendar distinction turns on regular years. In year seven the two contrasts disappear together only with imports and irregular years. The two contrasts are independent. They disagree precisely in the sabbatical year when import permission and calendar regularity have equal truth values. -/
namespace Talmud.ManaCalendarAndProduce
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "הָדָא", "דְּתֵימַר", "עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לְהָבִיא", "יֶרֶק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ.", "אֲבָל", "מִשֶּׁהִתִּיר", "רִבִּי", "לְהָבִיא", "יֶרֶק", "מִחוּצָה", "לָאָרֶץ", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁנֵי", "שָׁבוּעַ.", "תַּנִּי", "אֵין", "מְעַבְּרִין", "אֶת", "הַשָּׁנָה", "לֹא", "בִשְׁבִיעִית", "אֶלָּא", "בִשְׁאָר", "שְׁנֵי", "שָׁבוּעַ", "וְאִם", "עִבְּרוּהָ", "הֲרֵי", "זוּ", "מְעוּבֶּרֶת.", "אָמַר", "רִבִּי", "מָנָא", "הָדָא", "דְתֵימַר", "בָּרִאשׁוֹנָה", "שֶׁהָיוּ", "הַשָׁנִים", "כְּסִדְרָן.", "אֲבָל", "עַכְשָׁיו", "שֶׁאֵין", "הַשָׁנִים", "כְּסִדְרָן", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁאַר", "שְׁנֵי", "שָׁבוּעַ."]

def produceDifference (sabbatical imports : Bool) := sabbatical && !imports
def yearDifference (sabbatical regular : Bool) := sabbatical && regular

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabi» then decide ((words.drop 9).take 3 = ["הִתִּיר", "רִבִּי", "לְהָבִיא"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 45).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (i r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 16).take 12 = ["אֲבָל", "מִשֶּׁהִתִּיר", "רִבִּי", "לְהָבִיא", "יֶרֶק", "מִחוּצָה", "לָאָרֶץ", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁנֵי", "שָׁבוּעַ."] ∧
     (words.drop 53).take 11 = ["אֲבָל", "עַכְשָׁיו", "שֶׁאֵין", "הַשָׁנִים", "כְּסִדְרָן", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁאַר", "שְׁנֵי", "שָׁבוּעַ."]) ∧
    ((produceDifference true i = false ∧ yearDifference true r = false) ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem consequence (s i r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 7).take 9 = ["עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לְהָבִיא", "יֶרֶק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ."] ∧
     (words.drop 49).take 4 = ["בָּרִאשׁוֹנָה", "שֶׁהָיוּ", "הַשָׁנִים", "כְּסִדְרָן."]) ∧
    (produceDifference s i ≠ yearDifference s r ↔ s = true ∧ i = r) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> cases r <;> decide

end Talmud.ManaCalendarAndProduce
