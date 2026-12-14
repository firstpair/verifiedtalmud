import VerifiedTalmud.Catalog
/-! 3:3:2–3. One beit seah is taken as 2,500 square cubits. Three ropes one above another leave a gap between each neighbouring pair. -/
namespace Talmud.PenOfTwoSeahs
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּמָּן", "תַּנִּינָן", "שָׂדֶה", "שֶׁנִּתְקַוְוצָה", "תִיזָּרַע", "לְמוֹצָאֵי", "שְׁבִיעִית.", "נִיטַּיְיבָה", "אוֹ", "שֶׁנִּידַּיְירָה", "לֹא", "תִיזָּרַע", "לְמוֹצָאֵי", "שְׁבִיעִית.", "אָמַר", "רִבִּי", "יוֹנָה", "כֵּינִי", "מַתְנִיתָא", "הָרוֹצֶה", "לְהַעֲמִיד", "צֹאן", "בְּתוֹךְ", "שָׂדֵהוּ", "עוֹשֶׂה", "סַהַר", "בֵּית", "סְאָתַיִם."]
def paragraph3 : List String := ["בַּכֹּל", "עוֹשִׂין", "סִיהָרִין", "בְּמַחֲצָלוֹת.", "וּבְקַשׁ", "וּבָאֲבָנִים.", "אֲפִילוּ", "שְׁלֹשָׁה", "חֲבָלִים", "זֶה", "לְמַעֲלָה", "מִזֶּה."]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 16).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (seah : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 25).take 3 = ["עוֹשֶׂה", "סַהַר", "בֵּית"]) ∧
    (seah = 2500 → 2 * seah = 5000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (ropes : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 35).take 5 = ["אֲפִילוּ", "שְׁלֹשָׁה", "חֲבָלִים", "זֶה", "לְמַעֲלָה"]) ∧
    (ropes = 3 → ropes - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PenOfTwoSeahs
