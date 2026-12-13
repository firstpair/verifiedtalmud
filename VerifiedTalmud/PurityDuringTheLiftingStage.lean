import VerifiedTalmud.Catalog
/-! 2:2:4. Rabbi Yona points to lifting as the difference in the account attributed to Rabbi Meir. In Rabbi Yehuda’s account the school of Hillel excepts lifting from the impure stages. Thus only the ruling for that school changes at this stage. Since lifting is separate from rubbing, the school of Shammai keeps the purity requirement at lifting in both reports. The schools agree on that requirement exactly in Rabbi Yehuda’s version. -/
namespace Talmud.PurityDuringTheLiftingStage
open Catalog

def words : List String := ["מַה", "בֵּינֵיהוֹן.", "אָמַר", "רִבִּי", "יוֹנָה", "שׁוֹלֶה", "בֵּינֵיהוֹן.", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "שׁוֹלֶה", "בְּיָדַיִם", "טְהוֹרוֹת", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "שׁוֹלֶה", "בְּיָדַיִם", "טְמֵאוֹת.", "תַּנֵּי", "זוֹ", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "אֲבָל", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "כָּל", "מַעֲשֶׂיהָ", "בְטָהֳרָה", "חוּץ", "מֵחֲפִיפָתָהּ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "כָּל", "מַעֲשֶׂיהָ", "בְטוּמְאָה", "חוּץ", "מִשְּׁלִיָּתָהּ.", "מַה", "בֵּינֵיהוֹן.", "אָמַר", "רִבִּי", "מַתַּנְיָה", "מְגִיגָה", "בֵּינֵיהוֹן.", "בֵּית", "שַׁמַּי", "אוֹמֵר", "מוֹגֵג", "בְּיָדַיִם", "טְהוֹרוֹת.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מוֹגֵג", "בְּיָדַיִם", "טְמֵאוֹת."]

def pureAtLift (yehuda shammai : Bool) := yehuda || shammai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["שׁוֹלֶה", "בְּיָדַיִם", "טְהוֹרוֹת", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "שׁוֹלֶה", "בְּיָדַיִם", "טְמֵאוֹת."] ∧
     (words.drop 40).take 5 = ["כָּל", "מַעֲשֶׂיהָ", "בְטוּמְאָה", "חוּץ", "מִשְּׁלִיָּתָהּ."]) ∧
    (pureAtLift false s ≠ pureAtLift true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 5 = ["כָּל", "מַעֲשֶׂיהָ", "בְטָהֳרָה", "חוּץ", "מֵחֲפִיפָתָהּ."] ∧
     (words.drop 40).take 5 = ["כָּל", "מַעֲשֶׂיהָ", "בְטוּמְאָה", "חוּץ", "מִשְּׁלִיָּתָהּ."]) ∧
    (pureAtLift y true = true ∧ (pureAtLift y true = pureAtLift y false ↔ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.PurityDuringTheLiftingStage
