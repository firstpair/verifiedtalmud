import VerifiedTalmud.Catalog
/-! 2:9:1–2. TEXTUAL ORDER Sixth and seventh blessings of the fast service. The Gemara explains the reversal by the desired ending about the land. -/
namespace Talmud.FastBlessingOrder
open Catalog

def prayers : List String := ["משנה:", "עַל", "הַשִּׁישִּׁית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "יוֹנָה", "מִמְּעֵי", "הַדָּגָה", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "הָעוֹנֶה", "בְּעֵת", "צָרָה.", "עַל", "הַשְּׁבִיעִית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "דָּוִד", "וְאֶת", "שְׁלֹמֹה", "בְנוֹ", "בִּירוּשָׁלַיִם", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "הַמְרַחֵם", "עַל", "הָאָרֶץ:"]

def identify (s : String) : Option Person :=
  if s = "יוֹנָה" then some «jonah» else if s = "דָּוִד" then some «king-david» else
    if s = "שְׁלֹמֹה" then some «king-solomon» else none

theorem division :
    (prayers.take 25).filterMap identify = [«jonah»] ∧
    (prayers.drop 25).filterMap identify = [«king-david»,«king-solomon»] := by decide

theorem reversal :
    prayers.filterMap identify = [«jonah»,«king-david»,«king-solomon»] ∧
    prayers.filterMap identify ≠ [«king-david»,«king-solomon»,«jonah»] := by decide

def proposed := [«king-david»,«king-solomon»,«elijah»,«jonah»]
def actual := [«elijah»,«jonah»,«king-david»,«king-solomon»]

theorem blocks : actual = proposed.drop 2 ++ proposed.take 2 ∧
    actual.getLast? = some «king-solomon» ∧ proposed.getLast? = some «jonah» := by decide

end Talmud.FastBlessingOrder
