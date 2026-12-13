import VerifiedTalmud.Catalog
/-! 16:6:2. Count the masculine form. The final case has the feminine verb twice, so the count of identical endings is three. The garment is introduced after the second occurrence and before the third. Its last clause follows the third occurrence. -/
namespace Talmud.RavParallelClosings
open Catalog

def words : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתָא.", "מִשֶּׁיֶּאֱחוֹז", "הָאוּר", "בָּהֶן.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בְּשֵׁם", "רַב.", "סֵפֶר", "שֶׁאָחַז", "בּוֹ", "הָאוּר", "מִצַּד", "אֶחָד", "נוֹתֵן", "מַיִם", "מִצַּד", "הַשֵּׁינִי.", "וְאִם", "כָּבָה", "כָבָה.", "אָחַז", "בּוֹ", "הָאוּר", "מִשְּׁנֵי", "צְדָדִין", "פּוֹשְׁטוֹ", "וְקוֹרֵא", "בוֹ.", "וְאִם", "כָּבָה", "כָבָה.", "טַלִּית", "שֶׁאָחַז", "בּוֹ", "הָאוּר", "מִצַּד", "אֶחָד", "נוֹתֵן", "מַיִם", "מִצַּד", "שֵׁינִי.", "וְאִם", "כָּבָה", "כָבָה.", "אָחַז", "בָּהּ", "הָאוּר", "מִשְּׁנֵי", "צְדָדִין", "נוֹטְלָהּ", "וּמִתְעַטֵּף", "בָּהּ.", "וְאִם", "כָּבְתָה", "כָבְתָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 1 = ["רַב."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 4 = ["סֵפֶר", "שֶׁאָחַז", "בּוֹ", "הָאוּר"] ∧
     (words.drop 38).take 4 = ["טַלִּית", "שֶׁאָחַז", "בּוֹ", "הָאוּר"] ∧
     (words.drop 59).take 3 = ["וְאִם", "כָּבְתָה", "כָבְתָה."]) ∧
    (hits.length = 3 ∧ 59 + 3 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 32).take 3 = ["פּוֹשְׁטוֹ", "וְקוֹרֵא", "בוֹ."] ∧
     (words.drop 38).take 4 = ["טַלִּית", "שֶׁאָחַז", "בּוֹ", "הָאוּר"] ∧
     (words.drop 56).take 3 = ["נוֹטְלָהּ", "וּמִתְעַטֵּף", "בָּהּ."]) ∧
    (hits[1]?.getD 0 + 3 = 38 ∧ 38 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 56) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavParallelClosings
