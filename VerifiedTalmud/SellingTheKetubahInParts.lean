import VerifiedTalmud.Catalog
/-! 11:3:1. The first flag says she has already sold part; the second that the Sages are followed. The first view requires court supervision for the rest; the Sages let her sell even four or five times. The first flag says the woman is divorced; the second that she sells for sustenance. A widow sells for sustenance without court; a divorcee only in court. -/
namespace Talmud.SellingTheKetubahInParts
open Catalog

def words : List String := ["משנה:", "מָכְרָה", "כְתוּבָּתָהּ", "אוֹ", "מִקְצָתָהּ", "נָתְנָה", "כְתוּבָּתָהּ", "לְאַחֵר", "אוֹ", "מִקְצָתָהּ", "לֹא", "תִמְכּוֹר", "אֶת", "הַשְּׁאָר", "אֶלָּא", "בְּבֵית", "דִּין.", "וַחֲכָמִים", "אוֹמְרִים", "מוֹכֶרֶת", "הִיא", "אֲפִילוּ", "אַרְבָּעָה", "וַחֲמִשָּׁה", "פְעָמִים.", "וּמוֹכֶרֶת", "לִמְזוֹנוֹת", "שֶׁלֹּא", "בְּבֵית", "דִּין", "וְכוֹתֶבֶת", "לִמְזוֹנוֹת", "מָכַרְתִּי.", "וּגְרוּשָׁה", "לֹא", "תִמְכּוֹר", "אֶלָּא", "בְּבֵית", "דִּין."]

abbrev firstViewNeedsCourt (soldPart followsSages : Bool) : Bool := soldPart && !followsSages
abbrev sagesNeedCourt (divorcee forSustenance : Bool) : Bool := divorcee

theorem textualCase (s : Bool) :
    ((words.drop 10).take 7 = ["לֹא", "תִמְכּוֹר", "אֶת", "הַשְּׁאָר", "אֶלָּא", "בְּבֵית", "דִּין."]) ∧
    (firstViewNeedsCourt true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d f : Bool) :
    ((words.drop 33).take 6 = ["וּגְרוּשָׁה", "לֹא", "תִמְכּוֹר", "אֶלָּא", "בְּבֵית", "דִּין."]) ∧
    (sagesNeedCourt d f = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.SellingTheKetubahInParts
