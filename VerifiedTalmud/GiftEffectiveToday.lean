import VerifiedTalmud.Catalog
/-! 3:7:15–16. After the definition of a present gift, Rabbi Abbahu and Rabbi Ila give the same four-word formulation in Rabbi Yoḥanan’s name. The question has a prefixed relative particle. Both matching clauses follow the question about the words from today. Both precede Rabbi Ammi’s reconsideration. -/
namespace Talmud.GiftEffectiveToday
open Catalog

def paragraph15 : List String := ["אֵי", "זוּ", "הִיא", "דִּיָיתֵיקֵי.", "תְּהֵא", "לִי", "לִהְיוֹת", "וְלַעֲמוֹד.", "וְאִם", "מֵתִי", "יִינָּתְנוּ", "נְכָסַיי", "לִפְלוֹנִי.", "אֵי", "זוּ", "הִיא", "מַתָּנָה.", "הֲרֵי", "כָּל", "נְכָסַי", "נְתוּנִין", "לִפְלוֹנִי", "מַתָּנָה", "מֵעַכְשָׁיו", "וְשֶׁתְּהֵא", "כָתוּב", "בָּהּ", "מֵהַיּוֹם."]
def paragraph16 : List String := ["אַחְתֵּיהּ", "דְּרִבִּי", "גּוּרִין", "כְּתָבָת", "נִיכְסֵי", "לְאַחֲוָהּ", "וּסְלַק", "אַחוֹי", "רַבָּא", "פִּיְיסָהּ", "וּכְתָבָת", "לֵיהּ.", "אֲתָאי", "עוּבְדָּא", "קוֹמוֹי", "רִבִּי", "אִימִּי", "אָמַר", "כֵּן", "אָמַר", "רִבִּי", "יוֹחָנָן", "חוֹזֵר", "בּוֹ.", "אָמַר", "רִבִּי", "זְעִירָא", "לֹא", "מוֹדֵי", "רִבִּי", "יוֹחָנָן", "שֶׁאִם", "הָיָה", "כָּתוּב", "בָּהּ", "מֵהַיּוֹם", "שֶׁאֵינוֹ", "יָכוֹל", "לַחְזוֹר", "בּוֹ.", "אֲתָא", "רִבִּי", "אַבָּהוּ", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵינוֹ", "יָכוֹל", "לַחְזוֹר", "בּוֹ.", "אֲתָא", "רִבִּי", "לָא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵינוֹ", "יָכוֹל", "לַחְזוֹר", "בּוֹ.", "וְאַנְהָר", "רִבִּי", "אִימִּי", "וְחָזַר", "עוּבְדָּא."]

def words : List String := paragraph15 ++ paragraph16
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 74).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 43).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 69).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 79).take 2 = ["רִבִּי", "לָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 27).take 1 = ["מֵהַיּוֹם."] ∧
     (words.drop 59).take 5 = ["שֶׁאִם", "הָיָה", "כָּתוּב", "בָּהּ", "מֵהַיּוֹם"] ∧
     (words.drop 74).take 4 = ["אֵינוֹ", "יָכוֹל", "לַחְזוֹר", "בּוֹ."]) ∧
    (hits.length = 2 ∧ paragraph15.length < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 69).take 5 = ["רִבִּי", "אַבָּהוּ", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן"] ∧
     (words.drop 79).take 5 = ["רִבִּי", "לָא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן"] ∧
     (words.drop 88).take 5 = ["וְאַנְהָר", "רִבִּי", "אִימִּי", "וְחָזַר", "עוּבְדָּא."]) ∧
    (hits.all (fun i => 59 < i && i < 88) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftEffectiveToday
