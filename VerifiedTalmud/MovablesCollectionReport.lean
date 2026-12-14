import VerifiedTalmud.Catalog
/-! 5:3:7. Record the attribution in this paragraph. The patronymic is written בר בא here. He speaks in the first person of a collection he and his teachers carried out. No earlier authority is recorded. -/
namespace Talmud.MovablesCollectionReport
open Catalog

def words : List String := ["גְּזַר", "דִּין", "נְפַק.", "צִיפּוֹר", "בַּת", "אַבְשָׁלוֹם.", "רִבִּי", "סִימוֹן", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא.", "אֲנָא", "וְרַבּוֹתֵינוּ", "גָּבִינוּ", "לָהּ", "מִן", "הַמְטַלְטְלִין", "כְּמִנְהַג", "מְקוֹמָהּ."]

abbrev source (p : Person) : Option Person := if p = «rabbi-simon» then some «rabbi-shimon-b-abba» else if p = «rabbi-yaakov-b-idi» then some «rabbi-shimon-b-abba» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 7).take 1 = ["סִימוֹן"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 9).take 3 = ["יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 14).take 2 = ["שִׁמְעוֹן", "בַּר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 6).take 10 = ["רִבִּי", "סִימוֹן", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בַּר"]) ∧
    (source «rabbi-simon» = some «rabbi-shimon-b-abba» ∧ source «rabbi-simon» = source «rabbi-yaakov-b-idi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 19).take 6 = ["גָּבִינוּ", "לָהּ", "מִן", "הַמְטַלְטְלִין", "כְּמִנְהַג", "מְקוֹמָהּ."]) ∧
    (source «rabbi-shimon-b-abba» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovablesCollectionReport
