import VerifiedTalmud.Catalog
/-! 3:6:10. The flags mark a relation in the ascending and in the descending line. Rav Huna says this on hearing that the litigant had accepted him as judge in his brother-in-law’s case. Rav Yirmeya, taken as Rav Yirmeya bar Abba the student of Rav, and Rav. The English translation reads Rav Yehuda in the name of Rav. -/
namespace Talmud.AboveAndBelowAlike
open Catalog

def words : List String := ["כְּהָדָא", "אֲגִיסֵיהּ", "דְּרַב", "הוּנָא", "הֲוָה", "לֵיהּ", "דִּין", "עִם", "חַד", "בַּר", "נַשׁ.", "אָמַר.", "כָּל", "מַה", "דְּרַב", "הוּנָא", "אָמַר", "אֲנָא", "מְקַבֵּל", "עָלַי.", "שָׁמַע", "רַב", "הוּנָא", "וְאָמַר", "כְּהָדֵין.", "יוֹדַעְנִי", "כְּשֵׁם", "שֶׁאָמְרוּ", "מִלְּמַעֲלָן", "כָּךְ", "אָמְרוּ", "מִלְּמַטָּן.", "רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "יוּדָה."]

abbrev related (above below : Bool) : Bool := above || below

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 3 = ["אֲגִיסֵיהּ", "דְּרַב", "הוּנָא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 32).take 3 = ["רַב", "יִרְמְיָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 34).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["כְרִבִּי", "יוּדָה."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 6 = ["כְּשֵׁם", "שֶׁאָמְרוּ", "מִלְּמַעֲלָן", "כָּךְ", "אָמְרוּ", "מִלְּמַטָּן."]) ∧
    (related a b = related b a ∧ (related a b = false ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 7 = ["רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "יוּדָה."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AboveAndBelowAlike
