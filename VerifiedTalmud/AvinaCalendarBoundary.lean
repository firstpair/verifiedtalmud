import VerifiedTalmud.Catalog
/-! 6:8:15. Isolate Rabbi Avina’s age threshold. A calendar extension moves the relevant anniversary by extra days. No other legal condition is modeled. Count elapsed days from the original threshold. Equality with the elapsed time still reaches the revised threshold. -/
namespace Talmud.AvinaCalendarBoundary
open Catalog

def words : List String := ["רִבִּי", "הוֹשַׁעְיָה", "כַּד", "הֲוָה", "מְקַבֵּל", "סַהֲדָיָא", "בְּעֵין", "טָב", "הֲוָה", "אֲמַר", "לוֹן.", "הֲווֹן", "יָדְעִין", "כַּמָּה", "עֵדוּת", "יוֹצֵא", "מִפִּיכֶם.", "כַּמָּה", "שְׂכַר", "בָּתִּים", "יוֹצֵא", "מִפִּיכֶם.", "אָמַר", "רִבִּי", "אֲבִינָא.", "אִין", "כָּךְ", "הוּא", "אֲפִילוּ", "דִינֵי", "נְפָשׁוֹת.", "בַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "בָּא", "עָלֶיהָ", "הֲרֵי", "זֶה", "בִסְקִילָה.", "נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "וּבָא", "עָלֶיהָ", "אֵינוֹ", "בִּסְקִילָה.", "אָמַר", "רִבִּי", "אָבוּן.", "אֶקְרָא", "לֵאלֹהִים", "עֶלְיוֹן", "לָאֵל", "גּוֹמֵר", "עָלַי.", "בַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "בְּתוּלִין", "חוֹזְרִין", "וְאִם", "לָאו", "אֵינָן", "חוֹזְרִין."]

def reaches (speaker : Person) (age limit extra : Nat) := speaker = «rabbi-avina» ∧ limit + extra ≤ age

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 1 = ["הוֹשַׁעְיָה"]) else
  if p = «rabbi-avina» then decide ((words.drop 24).take 1 = ["אֲבִינָא."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 51).take 1 = ["אָבוּן."]) else
  false

theorem textualCase (age limit extra : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 22).take 9 = ["אָמַר", "רִבִּי", "אֲבִינָא.", "אִין", "כָּךְ", "הוּא", "אֲפִילוּ", "דִינֵי", "נְפָשׁוֹת."] ∧
     (words.drop 41).take 4 = ["נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ"]) ∧
    ((reaches «rabbi-avina» age limit 0 ∧ ¬ reaches «rabbi-avina» age limit extra) ↔ limit ≤ age ∧ age < limit + extra) := by
  refine ⟨by decide, ?_⟩
  simp [reaches] <;> omega

theorem consequence (limit elapsed extra : Nat) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 41).take 4 = ["נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ"]) ∧
    (¬ reaches «rabbi-avina» (limit + elapsed) limit extra ↔ elapsed < extra) := by
  refine ⟨by decide, ?_⟩
  simp [reaches] <;> omega

end Talmud.AvinaCalendarBoundary
