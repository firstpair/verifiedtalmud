import VerifiedTalmud.Catalog
/-! 5:5:1. The flags mark Rabbi Shimon’s view and that the claim includes payments other than the fine. The anonymous Mishnah holds him liable for the oath. Plain Rabbi Shimon of the Mishnah is taken to be Rabbi Shimon bar Yoḥai. Rabbi Shimon: one does not pay a fine on his own admission, so an oath about the fine alone concerns no money. The Sages answer that he pays shame and blemish on his own admission, so the oath does concern money. -/
namespace Talmud.OathOverAFineForSeduction
open Catalog

def words : List String := ["משנה:", "אָנַסְתָּה", "וּפִיתִּיתָה", "אֶת", "בִּתִּי", "וְהוּא", "אוֹמֵר", "לֹא", "אָנַסְתִּי", "וְלֹא", "פִיתִּיתִי.", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "רִבִּי", "שִׁמְעוֹן", "פּוֹטֵר", "שֶׁאַינוֹ", "מְשַׁלֵּם", "קְנָס", "עַל", "פִּי", "עַצְמוֹ.", "אָמְרוּ", "לוֹ", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "מְשַׁלֵּם", "קְנָס", "עַל", "פִּי", "עַצְמוֹ", "מְשַׁלֵּם", "בּוֹשֶׁת", "וּפְגָם", "עַל", "פִּי", "עַצְמוֹ:"]

abbrev oathLiable (simeonView coversNonFine : Bool) : Bool := !simeonView || coversNonFine

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן"]) ∧
    (oathLiable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 6 = ["שֶׁאֵינוֹ", "מְשַׁלֵּם", "קְנָס", "עַל", "פִּי", "עַצְמוֹ"]) ∧
    (oathLiable true false = false ∧ oathLiable s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OathOverAFineForSeduction
