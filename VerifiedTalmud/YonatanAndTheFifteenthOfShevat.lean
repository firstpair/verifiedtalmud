import VerifiedTalmud.Catalog
/-! 2:4:4. Rabbi Yonatan applies the calendar-year rule even to an intercalated year. When dates are counted from the start of Shevat, a one-day step changes the classification precisely after the fourteenth. Compare the calendar rule with a hypothetical later seasonal boundary. Only days from the fifteenth through the day before that boundary distinguish the two. No seasonal offset is specified in the passage. -/
namespace Talmud.YonatanAndTheFifteenthOfShevat
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הַכֹּל", "מוֹדִין", "שֶׁרֹאשׁ", "הַשָּׁנָה", "שֶׁלֹּוֹ", "בְּט\"ו", "בִּשְׁבָט.", "רִבִּי", "יוֹחָנָן", "שָׁאַל", "לְרִבִּי", "יוֹנָתָן.", "כְּסִדְרָן", "שֶׁלְּשָׁנִים", "אוֹ", "כְסִדְרָן", "שֶׁלִּתְקוּפוֹת.", "אָמַר", "לֵיהּ", "כְּסִדְרָן", "שֶׁלְּשָׁנִים", "וַאֲפִילוּ", "שָׁנָה", "מְעוּבֶּרֶת."]

def crossed (day : Nat) := 15 ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-simon» then decide ((words.drop 7).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yonatan» then decide ((words.drop 24).take 2 = ["לְרִבִּי", "יוֹנָתָן."]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 14).take 7 = ["הַכֹּל", "מוֹדִין", "שֶׁרֹאשׁ", "הַשָּׁנָה", "שֶׁלֹּוֹ", "בְּט\"ו", "בִּשְׁבָט."] ∧
     (words.drop 33).take 5 = ["כְּסִדְרָן", "שֶׁלְּשָׁנִים", "וַאֲפִילוּ", "שָׁנָה", "מְעוּבֶּרֶת."]) ∧
    ((¬ crossed d ∧ crossed (d+1)) ↔ d = 14) := by
  refine ⟨by decide, ?_⟩
  unfold crossed
  omega

theorem consequence (d k : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 26).take 5 = ["כְּסִדְרָן", "שֶׁלְּשָׁנִים", "אוֹ", "כְסִדְרָן", "שֶׁלִּתְקוּפוֹת."] ∧
     (words.drop 26).take 2 = ["כְּסִדְרָן", "שֶׁלְּשָׁנִים"]) ∧
    ((crossed d ∧ ¬ 15+k ≤ d) ↔ 15 ≤ d ∧ d < 15+k) := by
  refine ⟨by decide, ?_⟩
  unfold crossed
  omega

end Talmud.YonatanAndTheFifteenthOfShevat
