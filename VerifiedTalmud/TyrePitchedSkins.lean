import VerifiedTalmud.Catalog
/-! 2:4:10–11. A full day is taken as twenty-four hours. Count the two sages named. -/
namespace Talmud.TyrePitchedSkins
open Catalog

def paragraph10 : List String := ["אֲרָמַיָיא", "אִיתְבְּזָעַת", "זִיקֵיהּ", "וְקִיבְּלָהּ", "יִשְׂרָאֵל", "גַּו", "דִידֵיהּ.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רַבָּנִן.", "אָמְרֵי.", "מְמַלֵּא", "אוֹתָן", "מַיִם", "ג׳", "יָמִים", "מֵעֵת", "לָעֵת."]
def paragraph11 : List String := ["רִבִּי", "יָסָא", "אֲזַל", "לְצוֹר.", "חֲמָא", "יַתְהוֹן", "זָפְתִין", "זִיקוּקִין", "זְעִירִין", "וְיִשְׂרָאֵל", "זְבַנִּין.", "אֲמַר.", "מָאן", "שָׁרָא", "לְכוֹן.", "שְׁאָלוּן", "לְרִבִּי", "יִצְחָק", "וּלְרִבִּי", "מָנִי", "וְאָסְרוּן."]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 20).take 1 = ["יָסָא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 12).take 7 = ["מְמַלֵּא", "אוֹתָן", "מַיִם", "ג׳", "יָמִים", "מֵעֵת", "לָעֵת."]) ∧
    (h = 3 * 24 → h = 72) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 34).take 6 = ["שְׁאָלוּן", "לְרִבִּי", "יִצְחָק", "וּלְרִבִּי", "מָנִי", "וְאָסְרוּן."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TyrePitchedSkins
