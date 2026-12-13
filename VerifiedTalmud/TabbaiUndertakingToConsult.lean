import VerifiedTalmud.Catalog
/-! 6:3:4. After Shimon ben Shetaḥ’s objection, Yehuda ben Tabbai undertakes to give rulings only on his authority. The single breach is to rule without that authority. The undertaking does not require issuing a ruling. Refraining respects it regardless of whether authority is available. -/
namespace Talmud.TabbaiUndertakingToConsult
open Catalog

def words : List String := ["רָחוֹק", "מִבֵּית", "הַסְּקִילָה", "אַרְבַּע", "אַמּוֹת", "כול׳.", "אָמַר", "רִבִּי", "יְהוּדָה", "בֶּן", "טַבַּאי.", "אֶרְאֶה", "בִנְחָמָה", "אִם", "לֹא", "הָרַגְתִּי", "עֵד", "זוֹמֵם.", "שֶׁהָיוּ", "אוֹמְרִים.", "עַד", "שֶׁיֵּיהָרֵג.", "שֶׁנֶּאֱמַר", "נֶפֶשׁ", "תַּחַת", "נָפֶשׁ.", "אָמַר", "לוֹ", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח.", "אֶרְאֶה", "בִנְחָמָה", "אִם", "לֹא", "מַעֲלִים", "עָלֶיךָ", "כְּאִילּוּ", "שָׁפַכְתָּ", "דָּם", "נָקִי.", "בְּאוּתָהּ", "שָׁעָה", "קִיבֵּל", "עָלָיו", "שֶׁלֹּא", "יוֹרֶה", "אֶלָּא", "מִפִּי", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח."]

def keepsPledge (rules onAuthority : Bool) := !rules || onAuthority

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tabbai» then decide ((words.drop 7).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "טַבַּאי."]) else
  if p = «shimon-b-shetach» then decide ((words.drop 28).take 3 = ["שִׁמְעוֹן", "בֶּן", "שֶׁטַח."]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «yehudah-b-tabbai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 41).take 11 = ["בְּאוּתָהּ", "שָׁעָה", "קִיבֵּל", "עָלָיו", "שֶׁלֹּא", "יוֹרֶה", "אֶלָּא", "מִפִּי", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח."]) ∧
    (keepsPledge r a = false ↔ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «yehudah-b-tabbai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 45).take 7 = ["שֶׁלֹּא", "יוֹרֶה", "אֶלָּא", "מִפִּי", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח."]) ∧
    (keepsPledge false a = true ∧ keepsPledge true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TabbaiUndertakingToConsult
