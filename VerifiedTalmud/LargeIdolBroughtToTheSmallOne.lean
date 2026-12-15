import VerifiedTalmud.Catalog
/-! 2:3:24. The first flag marks a large idol, the second a small one. In the procession they carry the large idol to the small idol. Rebbi Ḥiyya, who reports this in Rebbi Joḥanan’s name, is left unnamed because the Jerusalem Talmud’s plain Rebbi Ḥiyya is not settled here. The first flag marks the reading with pe, the second the reading with bet. The reading with pe means idols; the one with bet means tumult. -/
namespace Talmud.LargeIdolBroughtToTheSmallOne
open Catalog

def words : List String := ["הַהוֹלְכִין", "בַּתַּרְפּוּת.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "תוֹרִיבֹס.", "מוֹלִיכִין", "עֲבוֹדָה", "זָרָה", "גְדוֹלָה", "אֶצֶל", "עֲבוֹדָה", "זָרָה", "קְטַנָּה.", "אִית", "תַּנָּיֵי", "תַנֵּי", "תַּרְפּוּת.", "מָּאן", "דְּאָמַר", "תַּרְפּוּת.", "תְּרָפִים.", "וּמָאן", "דָּמַר", "תַּרְבּוּת.", "תוֹרִיבוֹס."]

abbrev carriedTo (big small : Bool) : Bool := big && small
abbrev meansIdols (spelledWithPe spelledWithBet : Bool) : Bool := spelledWithPe && !spelledWithBet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["מוֹלִיכִין", "עֲבוֹדָה", "זָרָה", "גְדוֹלָה", "אֶצֶל", "עֲבוֹדָה", "זָרָה", "קְטַנָּה."]) ∧
    (carriedTo true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["מָּאן", "דְּאָמַר", "תַּרְפּוּת.", "תְּרָפִים."]) ∧
    (meansIdols true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LargeIdolBroughtToTheSmallOne
