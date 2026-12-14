import VerifiedTalmud.Catalog
/-! 4:7:5–6. Three: remembrance, kingship and shofar verses of calamity, each with its example verse. The first flag marks Rebbi Yose’s view, the second that one finishes with a Torah verse. Rebbi Yoḥanan reads the mishna: Rebbi Yose says one must finish with the Torah. Rebbi Yose is the Tanna quoted from the mishna, rabbi-yose-b-chalafta. The English drops “Rebbi Yose says” and makes the requirement Rebbi Yoḥanan’s own. -/
namespace Talmud.VersesOfCalamityAndTheTorahEnding
open Catalog

def paragraph5 : List String := ["אֵין", "מַזְכִּירִין", "זִכָּרוֹן", "וּמַלְכוּת", "וְשׁוֹפָר", "שֶׁלְּפּוּרְעָנוּת.", "זִכָּרוֹן", "דִּכְתִיב", "אוֹתָם", "זָכַר", "יְי", "וגו׳.", "מַלְכוּת", "דִּכְתִיב", "חַי", "אָנִי", "נְאֻם", "יי", "אֱלֹהִים", "אִם", "ל‌ֹא", "בְּיָד", "חֲזָקָה", "וגו׳.", "שׁוֹפָר", "דִּכְתִיב", "כִּי", "קוֹל", "שׁוֹפָר", "שׁוֹמַעַת", "נַפְשִׁי", "תְּרוּעַת", "מִלְחָמָ‍ה."]
def paragraph6 : List String := ["מַתְחִיל", "בַּתּוֹרָה", "וּמַשְׁלִים", "בַּנָּבִיא.", "מַה.", "לְשֶׁעָבַר.", "הָא", "כַתְּחִילָּה", "לֹא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "צָרִיךְ", "לְהַשְׁלִים", "בַּתּוֹרָה."]

def words : List String := paragraph5 ++ paragraph6
abbrev kindsExcluded : Nat := 3
abbrev validEnding (yoseView endsWithTorah : Bool) : Bool := endsWithTorah || !yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 47).take 3 = ["רִבִּי", "יוֹסֵה", "אוֹמֵר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["אֵין", "מַזְכִּירִין", "זִכָּרוֹן", "וּמַלְכוּת", "וְשׁוֹפָר", "שֶׁלְּפּוּרְעָנוּת."]) ∧
    (kindsExcluded = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 50).take 3 = ["צָרִיךְ", "לְהַשְׁלִים", "בַּתּוֹרָה."]) ∧
    (validEnding y t = true ↔ (t = true ∨ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

end Talmud.VersesOfCalamityAndTheTorahEnding
