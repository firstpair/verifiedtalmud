import VerifiedTalmud.Catalog
/-! 7:4:1. Use the one-versus-two distinction of the mishnah. If the father is in the same city, count months independently of festivals. The consequence at two is divorce with payment. Count festivals instead. Rabbi Yoḥanan and Rebbi Yose ben Rebbi Bun discuss which festival starts the count. Treat the qualifying festival count as an input. -/
namespace Talmud.VisitsToHerFather
open Catalog

def words : List String := ["משנה:", "הַמַּדִּיר", "אֶת", "אִשְׁתּוֹ", "שֶׁלֹּא", "תֵלֵךְ", "לְבֵית", "אָבִיהָ", "בִּזְמַן", "שֶׁהֵן", "עִמָּהּ", "בָּעִיר", "חֹדֶשׁ", "אֶחָד", "יְקַיֵים", "שְׁנַיִם", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה.", "וּבִזְמַן", "שֶׁהֵן", "בְּעִיר", "אֲחֶרֶת", "רֶגֶל", "אֶחָד", "יְקַיֵים", "שְׁנַיִם", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה."]

def context7s4p3 : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּרֶגֶל", "רְדוּפִין", "שָׁנוּ.", "אֵי", "זֶהוּ", "רֶגֶל", "הָרְדוּפִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "זֶה", "רֶגֶל", "רִאשׁוֹן", "שֶׁאָבִיה", "רוֹדְפָהּ", "לְבֵית", "בַּעֲלָהּ."]
def exceeded (sameTown : Bool) (months festivals : Nat) :=
  decide (2 ≤ if sameTown then months else festivals)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context7s4p3.drop 0).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((context7s4p3.drop 10).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (f : Nat) :
    ((words.drop 8).take 11 = ["בִּזְמַן", "שֶׁהֵן", "עִמָּהּ", "בָּעִיר", "חֹדֶשׁ", "אֶחָד", "יְקַיֵים", "שְׁנַיִם", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה."]) ∧
    (exceeded true 1 f = false ∧ exceeded true 2 f = true) := by
  refine ⟨by decide, ?_⟩
  simp [exceeded]

theorem consequence (m : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 19).take 11 = ["וּבִזְמַן", "שֶׁהֵן", "בְּעִיר", "אֲחֶרֶת", "רֶגֶל", "אֶחָד", "יְקַיֵים", "שְׁנַיִם", "יוֹצִיא", "וְיִתֵּן", "כְּתוּבָּה."]) ∧
    (exceeded false m 1 = false ∧ exceeded false m 2 = true) := by
  refine ⟨by decide, ?_⟩
  simp [exceeded]

end Talmud.VisitsToHerFather
