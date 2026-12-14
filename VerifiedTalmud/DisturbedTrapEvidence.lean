import VerifiedTalmud.Catalog
/-! 3:2:2. The flags mark a disturbed trap and a remaining doubt. The first proposal treats disturbance as decisive. It raises a doubt even where the trap was disturbed. Rabbi Yose son of Rabbi Bun then limits the case. -/
namespace Talmud.DisturbedTrapEvidence
open Catalog

def words : List String := ["הלכה:", "מִי", "מוֹדִיעַ.", "אִם", "נִתְקַלְקְלָה", "הַמְּצוּדָה.", "דָּבָר", "בָּרִיא", "שֶׁנִּיצּוֹדוּ", "מִבְּעוֹד", "יוֹם.", "אִם", "לֹא", "נִתְקַלְקְלָה", "הַמְּצוּדָה.", "דָּבָר", "בָּרִיא", "שֶׁלֹּא", "נִיצּוֹדוּ", "מִבְּעוֹד", "יוֹם.", "וַאֲפִילוּ", "נִתְקַלְקְלָה", "הַמְּצוּדָה.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "לֹא", "נִיצּוֹדוּ", "מִבְּעוֹד", "יוֹם.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵירִבִּי", "בּוּן.", "בְּפוֹרֵשׂ", "בַּחוֹרְשִׁין.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "דִּתַנִּינָן", "דָּגִים.", "וְדָגִים", "לֹא", "בְמָקוֹם", "שֶׁהֵן", "מְצוּיִין.", "וְהָכָא", "בְמָקוֹם", "שֶׁחַיָּה", "וָעוֹף", "מְצוּיִין."]

abbrev certain (disturbed doubt : Bool) := disturbed && !doubt

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 33).take 3 = ["יוֹסֵי", "בֵירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 3).take 8 = ["אִם", "נִתְקַלְקְלָה", "הַמְּצוּדָה.", "דָּבָר", "בָּרִיא", "שֶׁנִּיצּוֹדוּ", "מִבְּעוֹד", "יוֹם."]) ∧
    (certain d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d u : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 26).take 5 = ["שֶׁמָּא", "לֹא", "נִיצּוֹדוּ", "מִבְּעוֹד", "יוֹם."]) ∧
    (certain d u = true ↔ d = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

end Talmud.DisturbedTrapEvidence
