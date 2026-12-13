import VerifiedTalmud.Catalog
/-! 8:1:2. Count the common four-word phrase across the two attributions. Both transmissions give the same description. The first occurrence precedes the account of the pilgrims, while the last follows the later attribution. -/
namespace Talmud.TwoReportsAboutTheSite
open Catalog

def words : List String := ["הלכה:", "כָּל", "הָרוּקִּין", "כול׳.", "רִבִּי", "אַבִּין", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "קַצְרָן", "שֶׁלְגּוֹיִם", "הָיָה", "שָׁם.", "אָמַר", "רִבִּי", "חֲנִינָה.", "עֲרוּדוֹת", "הָיוּ", "נוֹחֲרִין", "בִּירוּשָׁלִַם", "וְהָיוּ", "עוֹלֵי", "רְגָלִים", "מִשְׁתַּקְּעִין", "בַּדָּם", "עַד", "אַרְכּוּבוֹתֵיהֶן.", "[וּבָאוּ", "לִפְנֵי", "חֲכָמִים", "וְלֹא", "אָמְרוּ", "לָהֶם", "דָּבָר.]", "רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "קַצְרָן", "שֶׁלְגּוֹיִם", "הָיָה", "שָׁם."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 11).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 36).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 6).take 5 = ["בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."] ∧
     (words.drop 11).take 4 = ["קַצְרָן", "שֶׁלְגּוֹיִם", "הָיָה", "שָׁם."] ∧
     (words.drop 36).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא"]) ∧
    (hits.length = 2 ∧ hits.getLast?.getD 0 + 4 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 23).take 4 = ["עוֹלֵי", "רְגָלִים", "מִשְׁתַּקְּעִין", "בַּדָּם"] ∧
     (words.drop 36).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְשֵׁם", "רִבִּי", "חֲנִינָה."]) ∧
    (hits.headD 0 < 23 ∧ 23 < (36 : Nat) ∧ 36 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsAboutTheSite
