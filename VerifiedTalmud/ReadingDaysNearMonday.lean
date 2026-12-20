import VerifiedTalmud.Catalog
/-! 1:2:1. Number Monday through Wednesday one to three and use Monday as the day of assembly in these examples. The walled city always follows the larger town by one day. Within these three examples only, remove Monday as proposed in the discussion. This leaves one or two days of anticipation. The schedule itself was conditional on the date. -/
namespace Talmud.ReadingDaysNearMonday
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "חָל", "לִהְיוֹת", "כַּשֵּׁנִי", "כְּפָרִים", "וַעֲיָירוֹת", "גְּדוֹלוֹת", "קוֹרִין", "בּוֹ", "בַּיּוֹם", "וּמוּקָּפוֹת", "חוֹמָה", "לְמָחָר.", "חָל", "לִהְיוֹת", "בַּשְּׁלִישִׁי", "אוֹ", "בָּרְבִיעִי", "כְּפָרִים", "מַקְדִּימִין", "לְיוֹם", "הַכְּנִיסָה", "וַעֲיָירוֹת", "גְּדוֹלוֹת", "קוֹרִין", "בּוֹ", "בַּיּוֹם", "וּמוּקָּפוֹת", "חוֹמָה", "לְמָחָר."]
def context1s2p2 : List String := ["הלכה:", "כָּל", "הֵן", "דְּתַנִּינָן", "חָל", "לִהִיוֹת", "בְּאַרְבָּעָה", "עָשָׂר", "אֲנָן", "קַיָימִין.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "מוּקָּפוֹת", "חוֹמָה", "לְמָחָר.", "אָמַר", "רִבִּי", "יוֹסֵה.", "לֵית", "כָּאן", "חָל", "לִהְיוֹת", "בַּשֵּׁינִי", "[וְלֵית", "כָּאן]", "חָל", "לִהְיוֹת", "בַּשַּׁבָּת.", "חָל", "לִהְיוֹת", "בַּשֵּׁינִי", "צוֹמָא", "רַבָּא", "בְּחַד", "בְּשׁוּבָא.", "חָל", "לִהְיוֹת", "בַּשַּׁבָּת", "צוֹמָא", "רַבָּא", "בָּעֲרוּבְתָא."]


def reading (day : Nat) := (1, day, day + 1)
def allowedWeekday (d : Nat) := 1 < d ∧ d < 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context1s2p2.drop 10).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem threeCommunities (d : Nat) :
    ((words.drop 5).take 9 = ["כְּפָרִים", "וַעֲיָירוֹת", "גְּדוֹלוֹת", "קוֹרִין", "בּוֹ", "בַּיּוֹם", "וּמוּקָּפוֹת", "חוֹמָה", "לְמָחָר."] ∧
     (words.drop 14).take 9 = ["חָל", "לִהְיוֹת", "בַּשְּׁלִישִׁי", "אוֹ", "בָּרְבִיעִי", "כְּפָרִים", "מַקְדִּימִין", "לְיוֹם", "הַכְּנִיסָה"]) ∧
    (1 ≤ d → d ≤ 3 → ((reading d).1 = (reading d).2.1 ↔ d = 1) ∧ (reading d).2.2 - (reading d).2.1 = 1) := by
  refine ⟨by decide, ?_⟩
  simp [reading] <;> omega

theorem calendarRestriction (d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context1s2p2.drop 22).take 5 = ["לֵית", "כָּאן", "חָל", "לִהְיוֹת", "בַּשֵּׁינִי"] ∧
     (words.drop 1).take 4 = ["כֵּיצַד", "חָל", "לִהְיוֹת", "כַּשֵּׁנִי"] ∧
     (words.drop 14).take 5 = ["חָל", "לִהְיוֹת", "בַּשְּׁלִישִׁי", "אוֹ", "בָּרְבִיעִי"]) ∧
    (1 ≤ d → d ≤ 3 → (allowedWeekday d ↔ (reading d).2.1 - (reading d).1 = 1 ∨ (reading d).2.1 - (reading d).1 = 2)) := by
  refine ⟨by decide, ?_⟩
  simp [reading, allowedWeekday] <;> omega

end Talmud.ReadingDaysNearMonday
