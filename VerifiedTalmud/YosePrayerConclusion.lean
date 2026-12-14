import VerifiedTalmud.Catalog
/-! 10:2:5. Read the two number words within the formula in Rabbi Yose son of Rabbi Bun’s report of local practice. Check the complete ending after the introduction of the concluding blessing. -/
namespace Talmud.YosePrayerConclusion
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "נְהִגִין", "תַּמָּן.", "בְּמָקוֹם", "שֶׁאֵין", "יַיִן", "שְׁלִיחַ", "צִיבּוּר", "יוֹרֵד", "לִפְנֵי", "הַתֵּיבָה", "וְאוֹמֵר", "בְּרָכָה", "אַחַת", "מֵעֵין", "שֶׁבַע.", "וְחוֹתֵם.", "מְקַדֵּשׁ", "יִשְׂרָאֵל", "וְיוֹם", "הַשַּׁבָּת."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def closing := (words.drop 21).map letters

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 1 = ["יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 7).take 3 = ["בְּמָקוֹם", "שֶׁאֵין", "יַיִן"] ∧
     (words.drop 16).take 4 = ["בְּרָכָה", "אַחַת", "מֵעֵין", "שֶׁבַע."]) ∧
    (letters (words.getD 17 "") = letters "אחת" ∧ letters (words.getD 19 "") = letters "שבע") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 21).take 4 = ["מְקַדֵּשׁ", "יִשְׂרָאֵל", "וְיוֹם", "הַשַּׁבָּת."]) ∧
    (closing = ["מקדש","ישראל","ויום","השבת"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosePrayerConclusion
