import VerifiedTalmud.Catalog
/-! 8:8:8. The two three-word openings are identical, but each is followed by a different patronymic. The observer and the authority ultimately quoted are distinct catalog entries. The particular response comes first. The consultation of Yohanan and his attribution to Shimon ben Yehotzadak intervene before the general statement about public property. -/
namespace Talmud.LakishAndYohananInThePublicPropertyReport
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲוָה", "בְּבוֹצְרָה.", "חָמְתוֹן", "מְזַלְּפִין", "לְהָדָא", "אַפְרוֹדִיטִי", "אָמַר", "לוֹן", "לֵית", "אֲסִיר.", "אָתָא", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק", "אֵין", "דָּבָר", "שֶׁל", "רַבִּים", "אָסוּר."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 24).take 3 = ["שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"] ∧
     (words.drop 23).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוֹצָדָק"] ∧
     (words.drop 27).take 5 = ["אֵין", "דָּבָר", "שֶׁל", "רַבִּים", "אָסוּר."]) ∧
    (hits.length = 2 ∧ words[hits.headD 0 + 3]? ≠ words[hits.getLast?.getD 0 + 3]? ∧ «rabbi-shimon-b-lakish» ≠ «rabbi-shimon-b-yehotsadak») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 10).take 4 = ["אָמַר", "לוֹן", "לֵית", "אֲסִיר."] ∧
     (words.drop 14).take 4 = ["אָתָא", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן."] ∧
     (words.drop 18).take 5 = ["אָמַר", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם"]) ∧
    (12 < 14 ∧ 14 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 + 4 = 27) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishAndYohananInThePublicPropertyReport
