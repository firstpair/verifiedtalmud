import VerifiedTalmud.Catalog
/-! 1:1:4. Rabbi Abba relates the egg’s status to preparation of the hen. In the festival case, the two alternatives make the hen’s prior designation decisive. In a comparison with an otherwise permitted egg available before the festival, changing the hen’s designation matters only for the newly laid egg. -/
namespace Talmud.EggPreparedThroughHen
open Catalog

def words : List String := ["אֲחֵרִים", "אוֹמְרים", "מִשֵּׁם", "רִבִּי", "לִעֶזֶר.", "תֵּיאָכֵל", "הִיא", "וְאִמָּהּ.", "[מָהוּ", "תֵּאָכֵל", "הִיא", "וְאִמָּהּ.]", "אָם", "הָ‍יתָה", "אִמָּהּ", "מוּכֶנֶת", "לִשְׁחִיטָה", "תְהֵא", "מוּתֶּרֶת.", "וְאִם", "לָאו", "אֲסוּרָה.", "וְאֵין", "כָּל", "הַתַּרְנוֹגְלִים", "מוּכָנִין", "לִשְׁחִיטָה.", "אָמַר", "רִבִּי", "בָּא.", "תֵּיאָכֵל", "בְּהָכֵינָהּ", "שֶׁלְאִמָּהּ."]

def edible (henPrepared laidToday : Bool) := !laidToday || henPrepared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 28).take 2 = ["רִבִּי", "בָּא."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 8 = ["אִמָּהּ", "מוּכֶנֶת", "לִשְׁחִיטָה", "תְהֵא", "מוּתֶּרֶת.", "וְאִם", "לָאו", "אֲסוּרָה."] ∧
     (words.drop 30).take 3 = ["תֵּיאָכֵל", "בְּהָכֵינָהּ", "שֶׁלְאִמָּהּ."]) ∧
    (edible p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 5).take 3 = ["תֵּיאָכֵל", "הִיא", "וְאִמָּהּ."] ∧
     (words.drop 30).take 3 = ["תֵּיאָכֵל", "בְּהָכֵינָהּ", "שֶׁלְאִמָּהּ."]) ∧
    (edible true f ≠ edible false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EggPreparedThroughHen
