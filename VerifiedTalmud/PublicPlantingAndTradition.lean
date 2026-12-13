import VerifiedTalmud.Catalog
/-! 1:2:4–5. Both instances of the Temple formulation appear in the subsequent challenge and answer, after the planting dispute. The last occurrence leads directly to the distinction between received tradition and Rabbi Yehudah’s own view. -/
namespace Talmud.PublicPlantingAndTradition
open Catalog

def paragraph4 : List String := ["נְטָעוֹ", "לָרַבִּים", "חַיָיב.", "רִבִּי", "יוּדָה", "פוֹטֵר.", "מִחְלְפָה", "שִׁיטָּתִין", "דְּרַבָּנִין.", "תַּמָּן", "אִינּוּן", "אָמְרִין", "יְרוּשָׁלֵם", "וְחוּץ", "לָאָרֶץ", "אֵין", "מִיטָּמִין", "בִּנְגָעִין.", "וְהָכָא", "אִינּוּן", "אָמְרִין", "הָכֵין.", "תַּמָּן", "וּבָא", "אֲשֶׁר", "לוֹ", "הַבָּיִת.", "פְּרָט", "לִירוּשָׁלֵם", "שֶׁהִיא", "לְכָל", "הַשְּׁבָטִים.", "בְּרַם", "הָכָא", "וּנְטַעְתֵּם", "מִכָּל", "מָקוֹם."]
def paragraph5 : List String := ["מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "תַּמָּן", "הוּא", "אוֹמֵר", "אֲנִי", "לֹא", "שָׁמַעְתִּי", "אֶלָּא", "בֵּית", "הַמִּקְדָּשׁ.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "תַּמָּן", "הוּא", "אָמַר", "אֲנִי", "לֹא", "שָׁמַעְתִּי", "אֶלָּא", "בֵּית", "הַמִּקְדָּשׁ", "שְׁמוּעָה", "אָמְרָהּ.", "בְּרַם", "הָכָא", "גַּרְמֵיהּ", "אָמַר."]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 44).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["נְטָעוֹ", "לָרַבִּים", "חַיָיב."] ∧
     (words.drop 3).take 3 = ["רִבִּי", "יוּדָה", "פוֹטֵר."] ∧
     (words.drop 44).take 6 = ["אֲנִי", "לֹא", "שָׁמַעְתִּי", "אֶלָּא", "בֵּית", "הַמִּקְדָּשׁ."]) ∧
    (hits.length = 2 ∧ hits.headD 0 ≥ paragraph4.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 2 = ["שְׁמוּעָה", "אָמְרָהּ."] ∧
     (words.drop 65).take 4 = ["בְּרַם", "הָכָא", "גַּרְמֵיהּ", "אָמַר."]) ∧
    (hits.getLast?.getD 0 + formula.length = 63 ∧ 63 < (67 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PublicPlantingAndTradition
