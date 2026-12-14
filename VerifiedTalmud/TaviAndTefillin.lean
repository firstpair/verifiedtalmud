import VerifiedTalmud.Catalog
/-! 10:1:7. Record the relation stated in the teaching. The sages did not protest against the slave. A true flag marks the case of a woman. -/
namespace Talmud.TaviAndTefillin
open Catalog

def words : List String := ["תַּנֵּי.", "אֶחָד", "הָאִישׁ", "וְאֶחָד", "הָאִשָּׁה.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מָאן", "דָּמַר.", "מְחוּוָּר", "הוּא.", "נִיחָא.", "מָאן", "דָּמַר.", "אֵינוֹ", "מְחוּוָּר.", "לֹא", "יְהֵא", "מְחוּוָּר", "אֶצֶל", "הָאִישׁ", "וִיהֵא", "מְחוּוָּר", "אֶצֶל", "הָאִשָּׁה.", "אָמַר", "רִבִּי", "לָעְזָר.", "מָאן", "תַּנָּא.", "אִשָּׁה.", "רַבָּן", "גַּמְלִיאֵל.", "דָּתַנֵּי.", "טָבִי", "עֶבֶד", "רַבָּן", "גַּמְלִיאֵל", "הָיָה", "נוֹתֵן", "תְּפִילִּין", "וְלֹא", "מִיחוּ", "בְיָדוֹ", "חֲכָמִים.", "וָכָא", "מִיחוּ", "בְיָדוֹ.", "הוּא", "עֶבֶד", "הִיא", "אִשָּׁה."]

abbrev master (p : Person) : Option Person := if p = «tavi» then some «rabban-gamliel» else none
abbrev protested (woman : Bool) := woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 1 = ["לָעְזָר."]) else
  if p = «rabban-gamliel» then decide ((words.drop 33).take 1 = ["גַּמְלִיאֵל."]) else
  if p = «tavi» then decide ((words.drop 35).take 1 = ["טָבִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (words.drop 35).take 11 = ["טָבִי", "עֶבֶד", "רַבָּן", "גַּמְלִיאֵל", "הָיָה", "נוֹתֵן", "תְּפִילִּין", "וְלֹא", "מִיחוּ", "בְיָדוֹ", "חֲכָמִים."]) ∧
    (master «tavi» = some «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (words.drop 49).take 4 = ["הוּא", "עֶבֶד", "הִיא", "אִשָּׁה."]) ∧
    (protested w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TaviAndTefillin
