import VerifiedTalmud.Catalog
/-! 10:2:21. Ahithophel’s warning about the house of David and his warning about dealings are unconditional. Only the planting advice depends on clear weather. For sons observing the first two warnings, the dew and heat interpretations affect the modeled verdict exactly when the weather tests disagree and the wheat is not sown. -/
namespace Talmud.AhithophelClearFestival
open Catalog

def words : List String := ["כֵּיצַד", "נִתְרָחֵק.", "וַאֲחִיתוֹפֶל", "רָאָה", "כִּי", "לֹא", "נֶעֶשְׂתָה", "עֲצָתוֹ", "וַיַּחֲבוֹשׁ", "אֶת", "חֲמוֹרוֹ", "וגו׳.", "שְׁלֹשָה", "דְבָרִים", "צִוָּה", "אֲחִיתוֹפֶל", "אֶת", "בָּנָיו.", "אָמַר", "לָהֶם.", "אַל", "תִּמְרְדוּ", "בְמַלְכוּת", "בֵּית", "דָּוִד.", "דְּאַשְׁכַּחְנַן", "דְּקוּדְשָׁא", "בְּרִיךְ", "הוּא", "נְסִיב", "לוֹן", "אַפִּין", "אֲפִילוּ", "בְּפַרְהֶסִיָּא.", "וְאַל", "תִּשְׂאוּ", "וְתִתְּנוּ", "עִם", "מִי", "שֶׁהַשָּׁעָה", "מְשַׂחֶקֶת", "לוֹ.", "וְאִם", "הָיְתָה", "הָעֲצֶרֶת", "בְּרוּרָה", "זִרְעוּ", "חִטִּים", "יָפוֹת.", "וְלָא", "יָדְעִין", "אִם", "בְּרוּרָה", "בְטַל", "וְאִם", "בְּרוּרָה", "בְשָׁרָב."]

def counsel (revolt dealings clear wheat : Bool) := !revolt && !dealings && (!clear || wheat)

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 14).take 2 = ["צִוָּה", "אֲחִיתוֹפֶל"]) else
  if p = «king-david» then decide ((words.drop 23).take 2 = ["בֵּית", "דָּוִד."]) else
  false

theorem textualCase (r d w : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 20).take 5 = ["אַל", "תִּמְרְדוּ", "בְמַלְכוּת", "בֵּית", "דָּוִד."] ∧
     (words.drop 34).take 8 = ["וְאַל", "תִּשְׂאוּ", "וְתִתְּנוּ", "עִם", "מִי", "שֶׁהַשָּׁעָה", "מְשַׂחֶקֶת", "לוֹ."] ∧
     (words.drop 42).take 7 = ["וְאִם", "הָיְתָה", "הָעֲצֶרֶת", "בְּרוּרָה", "זִרְעוּ", "חִטִּים", "יָפוֹת."]) ∧
    (counsel r d false w = true ↔ r = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> cases w <;> decide

theorem consequence (dew heat w : Bool) :
    (inPassage «achitofel» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 42).take 15 = ["וְאִם", "הָיְתָה", "הָעֲצֶרֶת", "בְּרוּרָה", "זִרְעוּ", "חִטִּים", "יָפוֹת.", "וְלָא", "יָדְעִין", "אִם", "בְּרוּרָה", "בְטַל", "וְאִם", "בְּרוּרָה", "בְשָׁרָב."]) ∧
    (counsel false false dew w ≠ counsel false false heat w ↔ dew ≠ heat ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases dew <;> cases heat <;> cases w <;> decide

end Talmud.AhithophelClearFestival
