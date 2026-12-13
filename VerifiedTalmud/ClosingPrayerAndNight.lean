import VerifiedTalmud.Catalog
/-! 4:1:15. On the reported parallel, Ne’ilah cannot stand in for the obligatory evening prayer. Here discharge means recognition of an evening prayer or its substitute. Rabbi Yehoshua regards evening prayer as optional. -/
namespace Talmud.ClosingPrayerAndNight
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "וְתַנֵּיי", "תַמָּן.", "תְּפִילַּת", "הָעֶרֶב", "מָהוּ.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר.", "חוֹבָה.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "רְשׁוּת.", "אָמַר", "רִבִּי", "חִינְנָא.", "אַתְיָין", "אִילֵּין", "פְּלוּגְוָותָא", "כְּהֵינֵּין", "פְּלוּגְוָותָא.", "מָאן", "דְּאָמַר", "חוֹבָה.", "אֵין", "נְעִילָה", "פוֹטֶרֶת", "שֶׁלְעֶרֶב.", "מָאן", "דְּאָמַר.", "רְשׁוּת.", "נְעִילָה", "פוֹטֶרֶת", "שֶׁלְעֶרֶב."]

def discharged (sage : Person) (closing evening : Bool) := evening || (closing && decide (sage = «rabbi-yehoshua-b-hananyah»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 1).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rabban-gamliel» then decide ((words.drop 10).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (closing evening : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 4 = ["רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר.", "חוֹבָה."] ∧
     (words.drop 29).take 4 = ["אֵין", "נְעִילָה", "פוֹטֶרֶת", "שֶׁלְעֶרֶב."]) ∧
    (discharged «rabban-gamliel» closing evening = true ↔ evening = true) := by
  refine ⟨by decide, ?_⟩
  cases closing <;> cases evening <;> decide

theorem consequence (closing evening : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "רְשׁוּת."] ∧
     (words.drop 30).take 3 = ["נְעִילָה", "פוֹטֶרֶת", "שֶׁלְעֶרֶב."]) ∧
    (discharged «rabban-gamliel» closing evening ≠ discharged «rabbi-yehoshua-b-hananyah» closing evening ↔ closing = true ∧ evening = false) := by
  refine ⟨by decide, ?_⟩
  cases closing <;> cases evening <;> decide

end Talmud.ClosingPrayerAndNight
