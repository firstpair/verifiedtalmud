import VerifiedTalmud.Catalog
/-! 1:4:10. Account 1 is that Daniel forbade the oil. Account 2 is that people went up to the King’s Mountain for it and were killed. It is given in the name of Rabbi Yoḥanan or of Rabbi Yehoshua ben Levi. Rabbi Aḥa, who transmits it with him, is not linked. -/
namespace Talmud.WhoForbadeTheOil
open Catalog

def words : List String := ["שַׁמָנָן.", "מִי", "אָסַר", "אֶת", "הַשֶּׁמֶן.", "רַב", "יְהוּדָה", "אָמַר.", "דָּנִיאֵל", "אָסַר", "אֶת", "הַשֶּׁמֶן.", "וַיָּשֶׂם", "דָּנִיֵּאל", "עַל", "לִיבּוֹ", "אֲשֶׁר", "לֹא", "יִתְגָּאַל", "בְּפַת", "בַּג", "הַמֶּלֶךְ", "וּבְיֵין", "מִשְׁתָּיו.", "רִבִּי", "אָחָא", "רִבִּי", "תַנְחוּם", "בַּר", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְאִית", "דְּאָמְרֵי", "לָהּ", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "שֶׁהָיוּ", "עוֹלִין", "עָלָיו", "לְהַר", "הַמֶּלֶךְ", "וְנֶהֱרָגִין", "עָלָיו."]

def tradition (p : Person) : Nat := if p = «rav-yehudah-b-yechezkel» then 1 else if p = «rabbi-tanchum-b-chiya» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 4 = ["רַב", "יְהוּדָה", "אָמַר.", "דָּנִיאֵל"]) else
  if p = «daniel» then decide ((words.drop 8).take 4 = ["דָּנִיאֵל", "אָסַר", "אֶת", "הַשֶּׁמֶן."]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((words.drop 26).take 4 = ["רִבִּי", "תַנְחוּם", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְאִית"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 37).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «daniel» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 7 = ["רַב", "יְהוּדָה", "אָמַר.", "דָּנִיאֵל", "אָסַר", "אֶת", "הַשֶּׁמֶן."]) ∧
    (tradition «rav-yehudah-b-yechezkel» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «daniel» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 41).take 7 = ["שֶׁהָיוּ", "עוֹלִין", "עָלָיו", "לְהַר", "הַמֶּלֶךְ", "וְנֶהֱרָגִין", "עָלָיו."]) ∧
    (tradition «rabbi-tanchum-b-chiya» = 2 ∧ tradition «rav-yehudah-b-yechezkel» ≠ tradition «rabbi-tanchum-b-chiya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoForbadeTheOil
