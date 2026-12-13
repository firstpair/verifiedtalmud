import VerifiedTalmud.Catalog
/-! 19:2:3. Isolating the objection based on intention, Rabbi Yehuda’s reservation and Rabbi Yose’s reply diverge when the intention is directed to Mount Gerizim. In this comparison a change of intention can change Rabbi Yehuda’s test but leaves Rabbi Yose’s test unchanged. No other condition is varied. -/
namespace Talmud.IntentionAndGerizim
open Catalog

def words : List String := ["תַּנֵּי.", "יִשְׂרָאֵל", "מָל", "אֶת", "הַכּוּתִי.", "וְכוּתִי", "אֵינוֹ", "מָל", "אֶת", "יִשְׂרָאֵל.", "מִפְּנֵי", "שֶׁמִּתְכַּוֵּין", "לְשֵׁם", "הַר", "גְּרִיזִים.", "דִּבְרֵי", "רִבִּי", "יוּדָן.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְכִי", "הֵיכָן", "מָצִינוּ", "שֶׁמִּילָה", "צְרִיכָה", "כַוָונָה.", "יְהֵא", "מָל", "וְהוֹלֵךְ", "לְשֵׁם", "הַר", "גְּרִיזִים", "עַד", "שֶׁתֵּצֵא", "נַפְשׁוֹ."]

def accepted (teacher : Person) (otherIntention : Bool) := decide (teacher = «rabbi-yose-b-chalafta») || !otherIntention

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["רִבִּי", "יוּדָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 8 = ["מִפְּנֵי", "שֶׁמִּתְכַּוֵּין", "לְשֵׁם", "הַר", "גְּרִיזִים.", "דִּבְרֵי", "רִבִּי", "יוּדָן."] ∧
     (words.drop 21).take 6 = ["וְכִי", "הֵיכָן", "מָצִינוּ", "שֶׁמִּילָה", "צְרִיכָה", "כַוָונָה."]) ∧
    (accepted «rabbi-yehudah-b-ilai» o ≠ accepted «rabbi-yose-b-chalafta» o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 9 = ["יְהֵא", "מָל", "וְהוֹלֵךְ", "לְשֵׁם", "הַר", "גְּרִיזִים", "עַד", "שֶׁתֵּצֵא", "נַפְשׁוֹ."]) ∧
    ((accepted «rabbi-yehudah-b-ilai» a ≠ accepted «rabbi-yehudah-b-ilai» b ↔ a ≠ b) ∧ accepted «rabbi-yose-b-chalafta» a = accepted «rabbi-yose-b-chalafta» b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IntentionAndGerizim
