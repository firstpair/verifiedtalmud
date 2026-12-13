import VerifiedTalmud.Catalog
/-! 3:6:9. DILEMMA Distinguish the level of confidence in accepting the second and third generations from Hisda’s question about the wife. -/
namespace Talmud.GenerationsQuestion
open Catalog

def words : List String := ["רַב", "חִסְדָּא", "בָעֵי.", "דּוֹר", "שְׁלִישִׁי", "מָהוּ", "שֶׁיְּהֵא", "מוּתָּר", "בְּאֵשֶׁת", "רִאשׁוֹן.", "מֹשֶׁה", "מָהוּ", "שֶׁיְּהֵא", "מוּתָּר", "בְּאֵשֶׁת", "פִּינְחָס.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "מְקַבְּלִין", "דּוֹר", "שֵׁינִי", "וְדוֹר", "שְׁלִישִׁי", "מִדּוֹחַק.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֲפִילוּ", "מֵרֵיוַח."]

def query (p a b : Person) := p = «rav-chisda» ∧ a = «moses» ∧ b = «pinchas» ∧
  words[1]? = some "חִסְדָּא" ∧ words[10]? = some "מֹשֶׁה" ∧ words[15]? = some "פִּינְחָס."
def answers (p q : Person) := p = «rabbi-shimon-b-lakish» ∧ q = «rabbi-yochanan-b-napacha» ∧ words[17]? = some "לָקִישׁ" ∧
  words[26]? = some "יוֹחָנָן"

theorem parallels : query «rav-chisda» «moses» «pinchas» ∧
    (words.drop 5).take 4 = (words.drop 11).take 4 ∧ words[9]? ≠ words[15]? := by
  unfold query; decide

theorem speakers : answers «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» ∧ words[24]? = some "מִדּוֹחַק." ∧
    words[29]? = some "מֵרֵיוַח." ∧ words[4]? = words[23]? := by unfold answers; decide

end Talmud.GenerationsQuestion
