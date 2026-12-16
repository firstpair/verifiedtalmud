import VerifiedTalmud.Catalog
/-! 4:4:1. For the listed communal acts including grace invoking the Name, ten is the minimum. Reserve one priest and count the nine other seats without excluding additional priests. This gives the same numerical threshold plus priestly representation. -/
namespace Talmud.TenPresentAndAPriestAmongThem
open Catalog

def words : List String := ["משנה:", "אֵין", "פּוֹרְסִין", "עַל", "שְׁמַע", "וְאֵין", "עוֹבְרִין", "לִפְנֵי", "הַתֵּיבָה", "וְאֵין", "נוֹשְׂאִין", "כַּפֵּיהֶם", "וְאֵין", "קוֹרִין", "בַּתּוֹרָה", "וְאֵין", "מַפְטִירִין", "בַּנָּבִיא", "וְאֵין", "עוֹשִׂין", "מַעֲמָד", "וּמוֹשָׁב", "וְאֵין", "אוֹמְרִים", "בִּרְכַּת", "אֲבֵלִים", "וַחֲתָנִים", "וְאֵין", "מְזַמְּנִין", "עַל", "הַמָּזוֹן", "בַּשֵּׁם", "פָּחוֹת", "מֵעֲשָׂרָה.", "וּבַקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן.", "וְאָדָם", "כַּיּוֹצֵא", "בָּהֶן:"]

abbrev quorum396 (n : Nat) := 10 ≤ n
abbrev panel396 (others priests : Nat) := 1 ≤ priests ∧ 9 ≤ others + (priests - 1)

theorem textualCase (n : Nat) :
    ((words.drop 27).take 7 = ["וְאֵין", "מְזַמְּנִין", "עַל", "הַמָּזוֹן", "בַּשֵּׁם", "פָּחוֹת", "מֵעֲשָׂרָה."]) ∧
    (quorum396 (9+n) ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold quorum396
  omega

theorem consequence (n p : Nat) :
    ((words.drop 34).take 6 = ["וּבַקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן.", "וְאָדָם", "כַּיּוֹצֵא", "בָּהֶן:"]) ∧
    (panel396 n p ↔ quorum396 (n+p) ∧ 0 < p) := by
  refine ⟨by decide, ?_⟩
  unfold panel396 quorum396
  omega

end Talmud.TenPresentAndAPriestAmongThem
