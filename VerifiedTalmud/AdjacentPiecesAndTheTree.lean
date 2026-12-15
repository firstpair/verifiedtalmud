import VerifiedTalmud.Catalog
/-! 1:7:2. Model Yehuda’s described union by placement together in one cavity. The comparison concerns the two arrangements in the passage. The vegetable in a tree lacks the side-by-side arrangement used to explain the earlier union. No general ruling on grafting is inferred. -/
namespace Talmud.AdjacentPiecesAndTheTree
open Catalog

def words : List String := ["הלכה:", "מֻחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "תַּמָּן", "הוּא", "אָמַר", "נוֹטֵל", "הוּא", "אָדָם", "מָעָה", "אַחַת", "מִפִּיטְמָא", "שֶׁל", "אֲבַטִּיחַ", "וּמָעָה", "אַחַת", "מִפִּיטְמוֹ", "שֶׁל", "תַּפּוּחַ", "וְנוֹתְנָן", "לְתוֹךְ", "גּוּמָא", "אַחַת", "וְהֵן", "מִתְאָחִין", "וְנַעֲשִׂין", "כִּלְאַיִם.", "וָכָא", "הוּא", "אָמַר", "הָכֵין.", "תַּמָּן", "עַל", "יְדֵי", "שֶׁהוּא", "נוֹתֵן", "זֶה", "בְצַד", "זֶה", "הֵן", "מִתְאָחִין", "וְנַעֲשִׂין", "כִּלְאַיִם.", "בְּרַם", "הָכָא", "יֶרֶק", "בְּאִילָן", "הוּא."]

abbrev joins (sameCavity sideBySide : Bool) := sameCavity && sideBySide

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["דְּרִבִּי", "יוּדָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 8 = ["וְנוֹתְנָן", "לְתוֹךְ", "גּוּמָא", "אַחַת", "וְהֵן", "מִתְאָחִין", "וְנַעֲשִׂין", "כִּלְאַיִם."]) ∧
    (joins true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 8 = ["תַּמָּן", "עַל", "יְדֵי", "שֶׁהוּא", "נוֹתֵן", "זֶה", "בְצַד", "זֶה"] ∧
     (words.drop 45).take 5 = ["בְּרַם", "הָכָא", "יֶרֶק", "בְּאִילָן", "הוּא."]) ∧
    (joins true true = true ∧ joins true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdjacentPiecesAndTheTree
