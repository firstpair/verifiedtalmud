import VerifiedTalmud.Catalog
/-! 1:2:8. The account associates the two huts of Remus and his companion with Jeroboam’s two calves. That episode comes second in the telling, after Solomon. The final synchronism pairs Elijah’s departure with the appointment of a king. The model records the narrative sequence without asserting historical simultaneity. -/
namespace Talmud.JeroboamRomanHuts
open Catalog

def words : List String := ["וְקָרַטֶסִיס.", "יוֹם", "שֶׁתָּפְשָׂה", "בוּ", "רוֹמֶי", "מַלְכוּת.", "וְלֹא", "כְבָר", "תַּנִּיתָהּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "פַּעַם", "שְׁנִיָיה.", "אָמַר", "רִבִּי", "לֵוִי.", "יוֹם", "שֶׁנִּתְחַתֵּן", "שְׁלֹמֹה", "לְפַרְעה", "נְכֹה", "מֶלֶךְ", "מִצְרַיִם", "יָרַד", "מִיכָאֵל", "וְנָעַץ", "קָנֶה", "בַיָּם", "וְהֶעֱלָה", "שִׁלְעֲטוּט", "וְנְעֲשֶׂה", "חוֹרֶשׁ", "גָּדוֹל", "וְזֶה", "הוּא", "כַּרַךְ", "גַּדוֹל", "שֶׁבְּרוֹמֶי.", "יוֹם", "שֶׁהֶעֱמִיד", "יָרָבְעַם", "שְׁנֵי", "עֶגְלֵי", "זָהָב", "בָּאוּ", "רוֹמֻס", "וְרוֹמִילֻס", "וּבָנוּ", "שְׁנֵי", "צְרִיפִים", "בְּרוֹמֶי.", "יוֹם", "שֶׁנִּסְתַּלֵּק", "בּוֹ", "אֵלִיָהוּ", "הוּעֲמַד", "מֶלֶךְ", "בְּרוֹמֶי.", "וּמֶלֶךְ", "אֵין", "בֶּאֱדוֹם", "נִצָּב", "מֶלֶךְ."]

def events : List Person := [«king-solomon»,«yerovam-(son-of-nebat)»,«elijah»]

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 43).take 1 = ["יָרָבְעַם"]) else
  if p = «remus» then decide ((words.drop 48).take 1 = ["רוֹמֻס"]) else
  if p = «elijah» then decide ((words.drop 57).take 1 = ["אֵלִיָהוּ"]) else
  if p = «king-solomon» then decide ((words.drop 21).take 1 = ["שְׁלֹמֹה"]) else
  false

theorem textualCase  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «remus» = true ∧
     inPassage «elijah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 19).take 3 = ["יוֹם", "שֶׁנִּתְחַתֵּן", "שְׁלֹמֹה"] ∧
     (words.drop 41).take 13 = ["יוֹם", "שֶׁהֶעֱמִיד", "יָרָבְעַם", "שְׁנֵי", "עֶגְלֵי", "זָהָב", "בָּאוּ", "רוֹמֻס", "וְרוֹמִילֻס", "וּבָנוּ", "שְׁנֵי", "צְרִיפִים", "בְּרוֹמֶי."]) ∧
    (events[0]? = some «king-solomon» ∧ events[1]? = some «yerovam-(son-of-nebat)» ∧ «remus» ∉ events) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «remus» = true ∧
     inPassage «elijah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 54).take 7 = ["יוֹם", "שֶׁנִּסְתַּלֵּק", "בּוֹ", "אֵלִיָהוּ", "הוּעֲמַד", "מֶלֶךְ", "בְּרוֹמֶי."]) ∧
    (events.getLast? = some «elijah» ∧ events.Nodup ∧ events.drop 1 = [«yerovam-(son-of-nebat)»,«elijah»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeroboamRomanHuts
