import VerifiedTalmud.Catalog
/-! 9:2:1. In the large and small configuration of the mishnah take the shared opening to span the smaller side and leave a margin on the larger. The later qualifications concerning alignment remain separate. Use the separate eruvin case of Rebbi Abun bar Cahana before Rebbi La. Model the doorway rationale of the mishnah by a remaining margin. This does not depend on resolving the order of the final breach phrases in the discussion. -/
namespace Talmud.AFullWidthBreach
open Catalog

def words : List String := ["משנה:", "גַּג", "גָּדוֹל", "סָמוּךְ", "לְקָטָן", "הַגָּדוֹל", "מוּתָּר", "וְהַקָּטָן", "אָסוּר.", "חָצֵר", "גְּדוֹלָה", "שֶׁנִּפְרְצָה", "לִקְטַנָּה", "הַגְּדוֹלָה", "מוּתֶּרֶת", "וְהַקְּטַנָּה", "אֲסוּרָה", "מִפְּנֵי", "שֶׁהִיא", "כְפִתְחָהּ", "שֶׁל", "גְּדוֹלָה."]

def context9s2p2 : List String := ["הלכה:", "גַּג", "גָּדוֹל", "סָמוּךְ", "לְקָטָן", "הַגָּדוֹל", "מוּתָּר", "וְהַקָּטָן", "אָסוּר.", "מַתְנִיתִין", "בְּאוֹתוֹ", "הַגַּג.", "אֲבָל", "בְּגַג", "אַחֵר", "אָסוּר.", "בְּשֶׁאֵינוֹ", "שָׁוֶה.", "אֲבָל", "אִם", "הָיָה", "שָׁוֶה", "מוּתָּר.", "מַתְנִיתִין", "פְלִיגָא", "עַל", "שְׁמוּאֵל.", "חָצֵר", "גְּדוֹלָה", "שֶׁנִּפְרְצָה", "לִקְטַנָּה", "הַגְּדוֹלָה", "מוּתֶּרֶת", "וְהַקְּטַנָּה", "אֲסוּרָה.", "וִיטַלְטְלוּ", "בָהּ", "עַד", "מְקוֹם", "מְחִיצוֹת.", "חֲבֵרַיָיה", "אָמְרִין", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "אֲחִיָיה.", "מַה", "דָמַר", "שְׁמוּאֵל.", "בְּשַׁבָּת", "זוֹ.", "מַה", "דְהִיא", "מַתְנִיתִין.", "בְּשַׁבָּת", "הַבָּאָה.", "מָה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁעִירְבוּ", "עֵירוּב", "אֶחָד.", "בֵּין", "בַּשַּׁבָּת", "זוֹ", "בֵין", "בַּשַּׁבָּת", "הַבָּאָה", "יְהוּ", "מוּתָּרִין.", "אִם", "בְּשֶׁלֹּא", "עִירְבוּ", "כָל", "עִיקָּר.", "בֵּין", "בַּשַּׁבָּת", "זוֹ", "בֵין", "בַּשַּׁבָּת", "הַבָּאָה", "יְהוּ", "אֲסוּרִין.", "מַה", "דַהֲוָה", "עוֹבְדְא", "הָכִי", "הֲוָה", "עוֹבְדְא.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "קוֹמֵי", "רִבִּי", "לָא.", "בְּשֶׁיעִירְבָה", "זוֹ", "בִפְנֵי", "עַצְמָהּ", "וְזוֹ", "בִפְנֵי", "עַצְמָהּ.", "אֲפִילוּ", "כֵן", "הַגְּדוֹלָה", "מוּתֶּרֶת.", "שֶׁנִּפְרְצָה", "בִמְלוֹאָהּ.", "וְקְּטַנָּה", "אֲסוּרָה.", "שֶׁלֹּא", "נִפְרְצָה", "בִמְלוֹאָהּ."]
def retained (edge gap : Nat) := decide (gap < edge)
def inPassage (p : Person) : Bool :=
  if p = «rebbi-abbin-b-cahana» then decide ((context9s2p2.drop 93).take 4 = ["רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context9s2p2.drop 97).take 3 = ["קוֹמֵי", "רִבִּי", "לָא."]) else
  false

theorem textualCase (a b : Nat) :
    ((words.drop 1).take 8 = ["גַּג", "גָּדוֹל", "סָמוּךְ", "לְקָטָן", "הַגָּדוֹל", "מוּתָּר", "וְהַקָּטָן", "אָסוּר."]) ∧
    (0 < b → b < a → retained a b = true ∧ retained b b = false) := by
  refine ⟨by decide, ?_⟩
  simp [retained]

theorem consequence (a b g : Nat) :
    (inPassage «rebbi-abbin-b-cahana» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 13).take 9 = ["הַגְּדוֹלָה", "מוּתֶּרֶת", "וְהַקְּטַנָּה", "אֲסוּרָה", "מִפְּנֵי", "שֶׁהִיא", "כְפִתְחָהּ", "שֶׁל", "גְּדוֹלָה."]) ∧
    (((context9s2p2.drop 100).take 7 = ["בְּשֶׁיעִירְבָה", "זוֹ", "בִפְנֵי", "עַצְמָהּ", "וְזוֹ", "בִפְנֵי", "עַצְמָהּ."]) ∧ (retained a g = true ∧ retained b g = false ↔ b ≤ g ∧ g < a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [retained, and_comm]

end Talmud.AFullWidthBreach
