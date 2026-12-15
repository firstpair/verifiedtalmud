import VerifiedTalmud.Catalog
/-! 4:4:11. Making is from new; erecting means that if it falls one may not set it up again. The first flag says the stele fell, the second that he sets it up again. Rebbi Hila is rabbi-ila-jerusalem, whose spelling רבי הילא is a catalog alias. They were said distributively: breaking, cutting down or tearing down applies to each object. Any one of the three flags suffices. Rebbi Bun bar Ḥiyya is the catalog entry whose alias is רבי בון בר חייה. -/
namespace Talmud.ReErectingAFallenStele
open Catalog

def words : List String := ["כְּתִיב", "לֹא", "תַעֲשׂוּ", "לָכֶם", "אֱלִילִים", "וּפֶסֶל", "וּמַצֵּבָה", "לֹא", "תָקִימוּ", "לָכֶם.", "לֹא", "הִיא", "עֲשִׂיָיה", "הִיא", "קִימָה.", "אָמַר", "רִבִּי", "הִילָא.", "עֲשִׁיָיה", "כַתְּחִילָּה.", "קִימָה", "כָּל", "שֶׁאִילּוּ", "תִפּוֹל", "לֹא", "יְקִימֶינָּה.", "כְּתִיב", "וְנִתַּצְתֶּם", "אֶת", "מִזְבְּחוֹתָם", "וְשִׁבַּרְתֶּם", "אֶת", "מַצֵּבוֹתָם.", "וּמְנַיִין", "לִיתֵּן", "אֶת", "הֶאָמוּר", "בָּזֶה", "לָזֶה", "וְאֶת", "הֶאָמוּר", "בָּזֶה", "לָזֶה.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "לִצְדָדִין", "אִיתְאֲמָרַת.", "אוֹ", "שִׁיבּוּר", "אוֹ", "גִידּוּעַ", "אוֹ", "נְתִיצָה", "לְכָל", "אַחַת", "וְאַחַת."]

abbrev forbiddenErecting (fell reErects : Bool) : Bool := fell && reErects
abbrev fulfilsDestruction (breaks cuts tears : Bool) : Bool := breaks || cuts || tears

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 15).take 3 = ["אָמַר", "רִבִּי", "הִילָא."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 43).take 5 = ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 20).take 6 = ["קִימָה", "כָּל", "שֶׁאִילּוּ", "תִפּוֹל", "לֹא", "יְקִימֶינָּה."]) ∧
    (forbiddenErecting true true = true ∧ forbiddenErecting f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b c t : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 50).take 9 = ["אוֹ", "שִׁיבּוּר", "אוֹ", "גִידּוּעַ", "אוֹ", "נְתִיצָה", "לְכָל", "אַחַת", "וְאַחַת."]) ∧
    (fulfilsDestruction true c t = true ∧ fulfilsDestruction b c true = true ∧ fulfilsDestruction false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> cases t <;> decide

end Talmud.ReErectingAFallenStele
