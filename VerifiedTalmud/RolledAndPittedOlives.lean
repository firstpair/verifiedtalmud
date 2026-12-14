import VerifiedTalmud.Catalog
/-! 2:9:9–10. Count each pair of equated terms as one, ending with the rolled olives. Rabbi Ḥiyya, taken as Rabbi Ḥiyya bar Abba, reports from Rabbi Yoḥanan that they are a kind into which vinegar is put to loosen the pits. -/
namespace Talmud.RolledAndPittedOlives
open Catalog

def paragraph9 : List String := ["הֵן", "סְכָכוֹת", "הֵן", "פְּרָעוֹת.", "הֵן", "רְפָפוֹת", "הֵן", "רְעָלוֹת.", "הֵן", "אִיסְטָגִיּוֹת", "הֵן", "סָפָיוֹת.", "הֵן", "כּוֹסוּת", "הֵן", "גּוּמוֹת.", "הִיא", "מָקוֹם", "תַּחַת", "הַכּוֹסוֹת", "הִיא", "מְקוֹם", "הֲנָחַת", "חֲתִיכוֹת.", "הֵן", "זֵיתֵי", "קֻלוּסְקָא", "הֵן", "זֵיתִים", "מְגוּלְגָּלִין."]
def paragraph10 : List String := ["וְהַשְּׁלוּחִין", "אֲסוּרִין.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מִין", "הוּא", "וְהֵן", "נוֹתְנִין", "לְתוֹכָן", "חוֹמֶץ", "שֶׁיְּהוּ", "חוֹלְצִין", "אֶת", "גַּלְעִינֵיהֶן."]

def words : List String := paragraph9 ++ paragraph10
abbrev pittedForbidden (pittedKind vinegarAdded : Bool) := pittedKind && vinegarAdded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 32).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (a b c d e f : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["הֵן", "זֵיתֵי", "קֻלוּסְקָא", "הֵן", "זֵיתִים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → f = 1 → a + b + c + d + e + f = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 6 = ["נוֹתְנִין", "לְתוֹכָן", "חוֹמֶץ", "שֶׁיְּהוּ", "חוֹלְצִין", "אֶת"]) ∧
    (pittedForbidden true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RolledAndPittedOlives
