import VerifiedTalmud.Catalog
/-! 5:3:1–2. Does not go out. One or two legs. -/
namespace Talmud.CamelWithPad
open Catalog

def paragraph1 : List String := ["משנה:", "וּבַמָּה", "אֵינָהּ", "יוֹצְאָה.", "לֹא", "יֵצֵא", "גָמָל", "בַּמְּטוּטֶלֶת", "לֹא", "עָקוּד", "וְלֹא", "רָגוּל", "וְכֵן", "שְׁאָר", "כָּל", "הַבְּהֵמוֹת.", "לֹא", "יִקְשׁוֹר", "גְּמַלִּים", "זֶה", "בָזֶה", "וְיִמְשׁוֹךְ.", "אֲבָל", "מַכְנִיס", "חֲבָלִים", "לְתוֹךְ", "יָדוֹ", "וְיִמְשׁוֹךְ", "וּבִלְבַד", "שֶׁלֹּא", "יִכְרוֹךְ:"]
def paragraph2 : List String := ["הלכה:", "וּבַמָּה", "אֵינָהּ", "יוֹצְאָה.", "לֹא", "יֵצֵא", "גָמָל", "בַּמְּטוּטֶלֶת.", "כְּהָדָא", "כֵיפְה", "דְהִיא", "מַשְׁוִיָּא", "גַבִּינְתָהּ.", "עָקוּד.", "בְּיָדוֹ", "אַחַת.", "רָגוּל.", "בִּשְׁתֵּי", "רַגְלָיו."]

def words : List String := paragraph1 ++ paragraph2
abbrev goOut4485 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 4 = ["לֹא", "יֵצֵא", "גָמָל", "בַּמְּטוּטֶלֶת"]) ∧
    (goOut4485 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 6 = ["עָקוּד.", "בְּיָדוֹ", "אַחַת.", "רָגוּל.", "בִּשְׁתֵּי", "רַגְלָיו."]) ∧
    (goOut4485 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CamelWithPad
