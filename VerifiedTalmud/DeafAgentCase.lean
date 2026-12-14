import VerifiedTalmud.Catalog
/-! 1:1:9. His question treats the two as standing or falling together. True records a deaf-mute, as Rabbi Abudimi says, and false a healthy person, as Rabbi Yose son of Rabbi Bun says. -/
namespace Talmud.DeafAgentCase
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוּדָן", "תַּמָּן", "בְּאוֹמֵר", "כָּךְ", "וְכָךְ", "עָשִׂיתִי", "הָכָא", "בְּאוֹמֵר", "כָּךְ", "וְכָךְ", "עֲשׂוּ.", "רִבִּי", "בִּנְיָמִין", "בֶּן", "לֵוִי", "בָּעֵי", "אִם", "יֵשׁ", "בּוֹ", "דַעַת", "לְשֶׁעָבַר", "יֵשׁ", "בּוֹ", "דַעַת", "לְהַבָּא", "אִם", "אֵין", "בּוֹ", "דַעַת", "לְשֶׁעָבַר", "אֵין", "בּוֹ", "דַעַת", "לְהַבָּא.", "אָמַר", "רִבִּי", "אֲבוּדַימִי", "בְּחֵרֵשׁ", "אֲנָן", "קַיָימִין", "וְאֵין", "שְׁלִיחוּת", "לְחֵרֵשׁ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְּבָרִיא", "אֲנָן", "קַיָימִין.", "וְלָמָּה", "אֵינוֹ", "גֶט", "אֲנִי", "אוֹמֵר", "מִתְעַסֵּק", "הָיָה", "בִשְׁטָרוֹתָיו.", "וְתַנֵּי", "כֵן", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בִּזְמָן", "שֶׁפִּירֵשׁ", "מִתּוֹךְ", "בּוּרְייוֹ.", "אֲבָל", "אִם", "נִשְׁתַּתֵּק", "מַחְמַת", "חוֹלְייוֹ", "דַּייוֹ", "פַּעַם", "אַחַת."]

abbrev futureMind (past : Bool) := past
abbrev setsCase (p : Person) : Option Bool := if p = «rebbi-eudaimon» then some true else if p = «rebbi-yose-b-rebbu-abun» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 2).take 1 = ["יוּדָן"]) else
  if p = «rebbi-benjamin-b-levi» then decide ((words.drop 14).take 3 = ["בִּנְיָמִין", "בֶּן", "לֵוִי"]) else
  if p = «rebbi-eudaimon» then decide ((words.drop 38).take 1 = ["אֲבוּדַימִי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 47).take 4 = ["יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rebbi-benjamin-b-levi» = true ∧
     inPassage «rebbi-eudaimon» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 18).take 9 = ["אִם", "יֵשׁ", "בּוֹ", "דַעַת", "לְשֶׁעָבַר", "יֵשׁ", "בּוֹ", "דַעַת", "לְהַבָּא"]) ∧
    (futureMind p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rebbi-benjamin-b-levi» = true ∧
     inPassage «rebbi-eudaimon» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 39).take 6 = ["בְּחֵרֵשׁ", "אֲנָן", "קַיָימִין", "וְאֵין", "שְׁלִיחוּת", "לְחֵרֵשׁ."] ∧
     (words.drop 51).take 3 = ["בְּבָרִיא", "אֲנָן", "קַיָימִין."]) ∧
    (setsCase «rebbi-eudaimon» = some true ∧ setsCase «rebbi-yose-b-rebbu-abun» = some false ∧ setsCase «rebbi-eudaimon» ≠ setsCase «rebbi-yose-b-rebbu-abun») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafAgentCase
