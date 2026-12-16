import VerifiedTalmud.Catalog
/-! 15:1:3. In the two cases under comparison the later teaching admits a single outside witness. Her own report is admitted under both. The passage distinguishes suspected harm by another from deliberate harm to oneself. This separates the outcomes only under the earlier rule. -/
namespace Talmud.HerOwnReportAndTheSingleWitness
open Catalog

def words : List String := ["לֹא", "סוֹף", "דָּבָר", "כַּמִּשְׁנָה", "הָאַחֲרוֹנָה", "שֶׁעֵד", "אֶחָד", "מַתִירָהּ.", "וַאֲפִילוּ", "כַמִּשְׁנָה", "הָרִאשׁוֹנָה", "שֶׁאֵין", "עֵד", "אֶחָד", "מַתִירָהּ", "הִיא", "מַתֶּרֶת", "עַצְמָהּ.", "מַה", "בֵּינָהּ", "לְעֵד", "אֶחָד.", "עֵד", "אֶחָד", "חָשׁוּד", "לְקַלְקְלָהּ.", "וְהִיא", "אֵינָהּ", "חֲשּׁוּדָה", "לְקַלְקֵל", "אֶת", "עַצְמָהּ."]

abbrev accepts447 (later selfReport : Bool) := later || selfReport

theorem textualCase (s : Bool) :
    ((words.drop 8).take 10 = ["וַאֲפִילוּ", "כַמִּשְׁנָה", "הָרִאשׁוֹנָה", "שֶׁאֵין", "עֵד", "אֶחָד", "מַתִירָהּ", "הִיא", "מַתֶּרֶת", "עַצְמָהּ."]) ∧
    (accepts447 true s ≠ accepts447 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    ((words.drop 22).take 10 = ["עֵד", "אֶחָד", "חָשׁוּד", "לְקַלְקְלָהּ.", "וְהִיא", "אֵינָהּ", "חֲשּׁוּדָה", "לְקַלְקֵל", "אֶת", "עַצְמָהּ."]) ∧
    (accepts447 l true ≠ accepts447 l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HerOwnReportAndTheSingleWitness
