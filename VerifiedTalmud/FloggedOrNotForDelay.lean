import VerifiedTalmud.Catalog
/-! 3:3:9. He is flogged. He is not flogged. Rabbi Zeira reports that Rabbi Yoḥanan was silent when challenged. -/
namespace Talmud.FloggedOrNotForDelay
open Catalog

def words : List String := ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "מִן", "מַה", "שֶׁעוֹבֵר", "בְּלֹא", "תַעֲשֶׂה", "אַתָּה", "יוֹדֵעַ", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא", "אָמַר", "לוֹקֶה.", "אָמַר", "רִבִּי", "זְעִירָא", "מֵתִיבִין", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "וְשָׁתִיק.", "מַה", "עוֹבֵר", "לוֹקֶה", "אוֹ", "אֵינוֹ", "לוֹקֶה.", "אָתָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵינוֹ", "לוֹקֶה.", "מַה", "קִיֵים", "רִבִּי", "יוֹחָנָן", "מְלֵאָתְךָ", "וְדִמְעָתְךָ", "לֹא", "תְאַחֵר.", "פָּתַר", "לָהּ", "בְּבִעוּר."]

def flogged (p : Person) : Option Bool := if p = «rabbi-yose-b-chanina» then some true else if p = «rabbi-yochanan-b-napacha» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 0).take 5 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה"]) else
  if p = «rav-zera» then decide ((words.drop 31).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 46).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 19).take 12 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא", "אָמַר", "לוֹקֶה."]) ∧
    (flogged «rabbi-yose-b-chanina» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 45).take 10 = ["אָתָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵינוֹ", "לוֹקֶה."]) ∧
    (flogged «rabbi-yochanan-b-napacha» = some false ∧ flogged «rabbi-yose-b-chanina» ≠ flogged «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FloggedOrNotForDelay
