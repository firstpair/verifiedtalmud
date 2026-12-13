import VerifiedTalmud.Catalog
/-! 1:8:4. The report first mentions flour already on hand, then the grinding of wheat. Both precede the request addressed to Rabbi Yonah. The request and the reply about festival equipment occur in that order, with the two final words recording the reaction. -/
namespace Talmud.ZeiraAndYonahFestivalWork
open Catalog

def words : List String := ["רַב", "הוֹשַׁעְיָה", "אִית", "לֵיהּ", "קֶמַח", "וְטָחַן", "חִטִּין.", "רִבִּי", "זְעוּרָה", "אָמַר", "לְרִבִּי", "יוֹנָה.", "פּוּק", "זְבוֹן", "לָן", "שִׁיחוֹרִין", "לְדוּכְנָה.", "אָמַר", "לֵיהּ.", "אִית", "לָן", "פִּילְחָא", "דְמוֹעֲדָא.", "וְאִיקְפַּד", "עֲלוֹי."]

def events : List Nat := [4, 5, 12, 21, 23]

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 2 = ["רַב", "הוֹשַׁעְיָה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 10).take 2 = ["לְרִבִּי", "יוֹנָה."]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 2).take 5 = ["אִית", "לֵיהּ", "קֶמַח", "וְטָחַן", "חִטִּין."] ∧
     (words.drop 12).take 3 = ["פּוּק", "זְבוֹן", "לָן"]) ∧
    ((events.take 3).Pairwise (· < ·) ∧ events.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 12).take 5 = ["פּוּק", "זְבוֹן", "לָן", "שִׁיחוֹרִין", "לְדוּכְנָה."] ∧
     (words.drop 19).take 4 = ["אִית", "לָן", "פִּילְחָא", "דְמוֹעֲדָא."] ∧
     (words.drop 23).take 2 = ["וְאִיקְפַּד", "עֲלוֹי."]) ∧
    ((events.drop 2).Pairwise (· < ·) ∧ events.getLast?.getD 0 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraAndYonahFestivalWork
