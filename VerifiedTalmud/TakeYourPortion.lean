import VerifiedTalmud.Catalog
/-! 8:4:1–2. Permitted. Take your share. -/
namespace Talmud.TakeYourPortion
open Catalog

def paragraph1 : List String := ["משנה:", "הַמְמַנֶּה", "אֲחֵרִים", "עִמּוֹ", "עַל", "חֶלְקוֹ", "רַשָּׁאִין", "לִיתֵּן", "לוֹ", "אֶת", "שֶׁלּוֹ", "וְהוּא", "אוֹכֵל", "מִשֶּׁלּוֹ", "וְהֵן", "אוֹכְלִין", "מִשֶּׁלָּהֶן:"]
def paragraph2 : List String := ["הלכה:", "בְּנֵי", "חֲבוּרָה", "שֶׁהָיוּ", "יָדָיו", "שֶׁלְאֶחָד", "מֵהֶן", "יָפוֹת.", "רַשַּׁאִין", "לוֹמַר", "לוֹ.", "טוּל", "חֶלְקָךְ", "וַאֲכוֹל", "לְעַצְמָךְ.", "לֹא", "סוֹף", "דָּבָר", "פֶּסַח.", "אֶלָּא", "אֲפִילוּ", "עָשׂוּ", "סִינְבּוֹל", "רַשַּׁאִין", "לוֹמַר", "לוֹ.", "טוּל", "חֶלְקָךְ", "וַאֲכוֹל", "לְעַצְמָךְ.", "אִם", "הָיוּ", "מַכִּירִין", "אוֹתוֹ.", "לְכָךְ", "הִתְנוּ", "עִמּוֹ", "מִשָּׁעָה", "רִאשׁוֹנְה."]

def words : List String := paragraph1 ++ paragraph2
abbrev separate4150 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["רַשָּׁאִין", "לִיתֵּן", "לוֹ", "אֶת", "שֶׁלּוֹ"]) ∧
    (separate4150 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["טוּל", "חֶלְקָךְ", "וַאֲכוֹל", "לְעַצְמָךְ."]) ∧
    (separate4150 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakeYourPortion
