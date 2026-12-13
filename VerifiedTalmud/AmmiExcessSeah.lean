import VerifiedTalmud.Catalog
/-! 4:1:4. Rabbi Ammi’s report from Rabbi Shimon ben Lakish considers two seahs separated for an actual obligation of one. The excess can cover a positive integral requirement elsewhere only if it is exactly one. When the original obligation is met, allocating from the excess covers a second requirement exactly when the combined obligation fits within the amount separated. -/
namespace Talmud.AmmiExcessSeah
open Catalog

def words : List String := ["אַף", "בְּטוֹעֶה", "כֵן.", "הָיָה", "סָבוּר", "שֶׁהוּא", "חַיָיב", "שְׁתֵּי", "סְאִין", "וְאֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אוֹתָהּ", "הַסְּאָה", "שֶׁהוּא", "מַפְרִישׁ", "עוֹשֶׂה", "אוֹתָהּ", "תְּרוּמָה", "עַל", "מָקוֹם", "אַחֵר.", "וְהָתַנִּינָן", "אֲבָל", "לֹא", "עַל", "מָקוֹם", "אַחֵר.", "תִּיפְתַּר", "בְּמַרְבֶּה", "בִּתְרוּמָה.", "נִיחָא", "בְּמַרְבֶּה", "בִּתְרוּמָה.", "וּבְמַעְשְׂרוֹת", "לֹא", "תַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מַעְשְׂרוֹת.", "אֶלָּא", "טַעֲמָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מִכֵּיוָן", "דּוּ", "אָמַר", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ", "מַה", "בֵין", "מוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "מַה", "בֵין", "מוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֵר."]

def extra (separated owed : Nat) := separated - owed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 13).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (need : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 10 = ["הָיָה", "סָבוּר", "שֶׁהוּא", "חַיָיב", "שְׁתֵּי", "סְאִין", "וְאֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת"] ∧
     (words.drop 20).take 10 = ["אוֹתָהּ", "הַסְּאָה", "שֶׁהוּא", "מַפְרִישׁ", "עוֹשֶׂה", "אוֹתָהּ", "תְּרוּמָה", "עַל", "מָקוֹם", "אַחֵר."]) ∧
    (0 < need → (need ≤ extra 2 1 ↔ need = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

theorem consequence (a s b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 12 = ["מַה", "בֵין", "מוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "מַה", "בֵין", "מוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֵר."]) ∧
    (a ≤ s → (b ≤ extra s a ↔ a+b ≤ s)) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

end Talmud.AmmiExcessSeah
