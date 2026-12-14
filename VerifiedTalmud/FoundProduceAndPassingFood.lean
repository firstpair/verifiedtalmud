import VerifiedTalmud.Catalog
/-! 3:3:1–2. Only if he first took it to eat and then decided to store it; if he took it so it would not spoil he is free. The first flag marks taking it to eat, the second storing. Rebbi Yose of the Mishnah is the Tanna Rabbi Yose ben Ḥalafta. The rule against passing by applied in earlier times; now it is permitted because of sorcery. The first flag marks the later period, the second the fear of sorcery. -/
namespace Talmud.FoundProduceAndPassingFood
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוֹצֵיא", "פֵּירוֹת", "בַּדֶּרֶךְ", "וּנְטָלָן", "לְאָכְלָן", "וְנִמְלַךְ", "לְהַצְנִיעַ", "לֹא", "יַצְנִיעַ", "עַד", "שֶׁיְּעַשֵּׂר.", "אִם", "מִתְּחִילָּה", "נְטָלָן", "בִּשְׁבִיל", "שֶׁלֹּא", "יֹאבֵדוֹ", "פָּטוּר.", "כָּל", "דָּבָר", "שֶׁאֵין", "אָדָם", "רְשַׁאי", "לְמוֹכְרוֹ", "דְמַאי", "לֹא", "יִשְלַח", "לַחֲבֵירוֹ", "דְמַאי.", "רִבִּי", "יוֹסֵי", "מַתִּיר", "בְּוַדַּאי", "וּבִלְבַד", "שֶׁיּוֹדִיעֶנּוּ."]
def paragraph2 : List String := ["הלכה:", "תַּנִּי", "אֵין", "מַעֲבִירִין", "עַל", "הָאוֹכְלִין.", "רִבִּי", "יַעֲקֹב", "בַּר", "זָבְדִי", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ", "הָא", "דָּמַר", "בָּרִאשׁוֹנָה.", "אֲבָל", "עַכְשָׁיו", "מוּתָּר", "מִפְּנֵי", "הַכְּשָׁפִים."]

def words : List String := paragraph1 ++ paragraph2
abbrev mustTithe (tookToEat storing : Bool) := tookToEat && storing
abbrev mayPassFood (later fearOfSorcery : Bool) := later && fearOfSorcery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 30).take 3 = ["רִבִּי", "יוֹסֵי", "מַתִּיר"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 43).take 3 = ["יַעֲקֹב", "בַּר", "זָבְדִי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 48).take 3 = ["אַבָּהוּ", "הָא", "דָּמַר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 6 = ["אִם", "מִתְּחִילָּה", "נְטָלָן", "בִּשְׁבִיל", "שֶׁלֹּא", "יֹאבֵדוֹ"]) ∧
    (mustTithe false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 46).take 5 = ["בְּשֵׁם", "רִבִּי", "אַבָּהוּ", "הָא", "דָּמַר"]) ∧
    (mayPassFood false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FoundProduceAndPassingFood
