import VerifiedTalmud.Catalog
/-! 1:3:6. Check that the two words occur twice, once in the verse and again in the exposition. Check that the second opening occurs four words after the first, with no intervening introduction. -/
namespace Talmud.LeviEarthRefrain
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לֵוִי.", "הַמַּיִם", "הָעֶלְיוֹנִים", "זְכָרִים", "וְהַתַּחְתּוֹנִים", "נְקֵבוֹת.", "מַה", "טַעַם.", "תִּפְתַּח", "אֶרֶץ", "וְיִפְרוּ", "יֶשַׁע.", "תִּפְתַּח", "אֶרֶץ.", "כִּנְקֵיבָה", "הַזֹּאת", "שֶׁהִיא", "פוֹתַחַת", "לִפְנִי", "הַזָּכָר.", "וְיִפְרוּ", "יֶשַׁע.", "זוֹ", "פִרְיָיה", "וְרִבְיָיה.", "וּצְדָקָה", "תַצְמִיחַ.", "זוֹ", "יְרִידַת", "גְּשָׁמִים.", "אֲנִי", "יְהֹוָה", "בְּרָאתִיו.", "לְכָךְ", "בְּרָאתִיו.", "לְתִיקּוּנוֹ", "וּלְיִישׁוּבוֹ", "שֶׁלְעוֹלָם.", "רִבִּי", "אָחָא.", "וְתַנֵּי", "לָהּ", "בְשֵׁם", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "וְלָמָּה", "נִקְרָא", "שְׁמָהּ", "רְבִיעָה.", "שֶׁהִיא", "רוֹבַעַת", "אֶת", "הָאָרֶץ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 2).take 1 = ["לֵוִי."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 48).take 1 = ["גַּמְלִיאֵל."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 3 = ["אָמַר", "רִבִּי", "לֵוִי."] ∧
     (words.drop 10).take 4 = ["תִּפְתַּח", "אֶרֶץ", "וְיִפְרוּ", "יֶשַׁע."]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 4 = ["תִּפְתַּח", "אֶרֶץ.", "כִּנְקֵיבָה", "הַזֹּאת"] ∧
     (words.drop 22).take 5 = ["וְיִפְרוּ", "יֶשַׁע.", "זוֹ", "פִרְיָיה", "וְרִבְיָיה."]) ∧
    (hits = [10, 10 + 4]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviEarthRefrain
