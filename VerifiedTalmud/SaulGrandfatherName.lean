import VerifiedTalmud.Catalog
/-! 3:7:4. Reish Lakish’s explanation of the name Ner occurs on both sides of the citations. The check concerns the arrangement of the argument. The first uses the bare noun and the second adds a possessive suffix. Both lead immediately to the same naming formula. -/
namespace Talmud.SaulGrandfatherName
open Catalog

def words : List String := ["כְּתִיב", "וְשָׂם", "דֶּרֶךְ", "אַרְאֶנּוּ", "בְּיֶשַׁע", "אֱלֹהִים.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהוּא", "תִיקּוּן", "וְסוֹפוֹ", "לְקִילְקוּל.", "דְּאָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "שָׁאוּל", "לֹא", "זָכָה", "לַמְּלוּכָה", "אֶלָּא", "עַל", "יְדֵי", "שֶׁהָיָה", "זְקֵינוֹ", "מַדְלִיק", "נֵר", "לָרַבִּים", "נִקְרָא", "שְׁמוֹ", "נֵר.", "כָּתוּב", "אֶחָד", "אוֹמֵר", "וְנֵר", "הוֹלִיד", "אֶת", "קִישׁ.", "וְכָתוּב", "אֶחָד", "אוֹמֵר", "קִישׁ", "בֶּן", "אֲבִיאֵל.", "וַהֲלֹא", "אֲבִיאֵל", "הָיָה", "שְׁמוֹ", "אֶלָּא", "עַל", "יְדֵי", "שֶׁהָיָה", "זְקֵינוֹ", "מַדְלִיק", "נֵרוֹ", "לָרַבִּים", "נִקְרָא", "שְׁמוֹ", "נֵר."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 30).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 18).take 1 = ["שָׁאוּל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 1 = ["לָקִישׁ"]) else
  if p = «abiel» then decide ((words.drop 47).take 1 = ["אֲבִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «king-saul» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abiel» = true ∧
     (words.drop 18).take 4 = ["שָׁאוּל", "לֹא", "זָכָה", "לַמְּלוּכָה"] ∧
     (words.drop 36).take 4 = ["וְנֵר", "הוֹלִיד", "אֶת", "קִישׁ."] ∧
     (words.drop 43).take 3 = ["קִישׁ", "בֶּן", "אֲבִיאֵל."]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 36 ∧ 36 < 43 ∧ 43 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-saul» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abiel» = true ∧
     (words.drop 27).take 3 = ["מַדְלִיק", "נֵר", "לָרַבִּים"] ∧
     (words.drop 46).take 4 = ["וַהֲלֹא", "אֲבִיאֵל", "הָיָה", "שְׁמוֹ"] ∧
     (words.drop 55).take 3 = ["מַדְלִיק", "נֵרוֹ", "לָרַבִּים"]) ∧
    (27 + 3 = hits.headD 0 ∧ 55 + 3 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaulGrandfatherName
