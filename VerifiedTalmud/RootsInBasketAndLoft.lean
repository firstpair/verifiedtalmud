import VerifiedTalmud.Catalog
/-! 5:1:8. The first two components of the status of rooted produce remain unchanged in either location, for all prior tithe and sabbatical classifications. In the explanation reported by Rabbi Yose in Rabbi Ila’s name, basket and loft lead to different full outcomes precisely for produce previously impure. -/
namespace Talmud.RootsInBasketAndLoft
open Catalog

def words : List String := ["הִשְׁרִישׁוּ", "בַּקּוּפָּה", "הֲרֵי", "הֵן", "בְּחֶזְקָתָן", "לְמַעְשְׂרוֹת", "וְלִשְׁבִיעִית", "וְאִם", "הָיוּ", "טְמֵאִין", "לֹא", "עָלוּ", "מִידֵי", "טוּמְאָתָן.", "הִשְׁרִישׁוּ", "בַּעֲלִיָּיה", "הֲרֵי", "הֵן", "בְּחֶזְקָתָן", "לְמַעְשְׂרוֹת", "וְלִשְׁבִיעִית", "וְאִם", "הָיוּ", "טְמֵיאִין", "עָלוּ", "מִטּוּמְאָתָן.", "בְּחֶזְקָתָן", "וְאַתְּ", "אָמַר", "עָלוּ.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "לָא", "הַתּוֹרָה", "רִיבָת", "בְּטָהֳרָת", "זְרָעִין", "מַה", "טַעֲמָא", "כִּי", "יִפּוֹל", "מִנִּבְלָתָם", "עַל", "כָּל", "זֶרַע", "זֵרוּעַ", "אֲשֶׁר", "יִזָּרֵעַ", "טָהוֹר", "הוּא."]

def statusAfter (loft tithe sabbath impure : Bool) := (tithe, sabbath, impure && !loft)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 33).take 2 = ["רִבִּי", "לָא"]) else
  false

theorem textualCase (l t s i : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 0).take 7 = ["הִשְׁרִישׁוּ", "בַּקּוּפָּה", "הֲרֵי", "הֵן", "בְּחֶזְקָתָן", "לְמַעְשְׂרוֹת", "וְלִשְׁבִיעִית"] ∧
     (words.drop 14).take 7 = ["הִשְׁרִישׁוּ", "בַּעֲלִיָּיה", "הֲרֵי", "הֵן", "בְּחֶזְקָתָן", "לְמַעְשְׂרוֹת", "וְלִשְׁבִיעִית"]) ∧
    ((statusAfter l t s i).1 = t ∧ (statusAfter l t s i).2.1 = s) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> cases s <;> cases i <;> decide

theorem consequence (t s i : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 10).take 4 = ["לֹא", "עָלוּ", "מִידֵי", "טוּמְאָתָן."] ∧
     (words.drop 24).take 2 = ["עָלוּ", "מִטּוּמְאָתָן."] ∧
     (words.drop 35).take 4 = ["הַתּוֹרָה", "רִיבָת", "בְּטָהֳרָת", "זְרָעִין"]) ∧
    (statusAfter true t s i ≠ statusAfter false t s i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> cases i <;> decide

end Talmud.RootsInBasketAndLoft
