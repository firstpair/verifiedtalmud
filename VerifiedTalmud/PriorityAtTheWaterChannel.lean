import VerifiedTalmud.Catalog
/-! 5:9:5. Holding the other conditions fixed, Shmuel’s broader test differs from the overhead-channel test precisely for a side channel without an overhead channel. If ease ranks ahead of nearness and nearness breaks ties, a farther cistern outranks a nearer one exactly when the former is easier and the latter difficult to use. This is the additional comparison reported after Shmuel. -/
namespace Talmud.PriorityAtTheWaterChannel
open Catalog

def words : List String := ["בּוֹר", "הַקָּרוֹב", "לָאַמָּה", "מִתְמַלֵּא", "רִאשׁוֹן.", "וְהוּא", "שֶׁתְּהֵא", "אַמַּת", "הַמַּיִם", "עוֹבֶרֶת", "עַל", "גַּבָּיו.", "שְׁמוּאֵל", "אָמַר.", "אֲפִילוּ", "מִן", "הַצַּד.", "תַּמָּן", "אָמְרִין.", "דִּרְחִיק", "וְנִיחָא", "לְמִישְׁתֵּי", "קָדִים", "לֵיהּ", "דִקְרִיב", "וְקָשֶׁה", "לְמִישְׁתֵּי."]

def first (shmuel over beside : Bool) := over || (shmuel && beside)
def preferred (near easy : Bool) := (if easy then 2 else 0) + (if near then 1 else 0 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["וְהוּא", "שֶׁתְּהֵא", "אַמַּת", "הַמַּיִם", "עוֹבֶרֶת", "עַל", "גַּבָּיו."] ∧
     (words.drop 12).take 5 = ["שְׁמוּאֵל", "אָמַר.", "אֲפִילוּ", "מִן", "הַצַּד."]) ∧
    (first true o s ≠ first false o s ↔ o = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (n f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 8 = ["דִּרְחִיק", "וְנִיחָא", "לְמִישְׁתֵּי", "קָדִים", "לֵיהּ", "דִקְרִיב", "וְקָשֶׁה", "לְמִישְׁתֵּי."]) ∧
    (preferred true n < preferred false f ↔ f = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

end Talmud.PriorityAtTheWaterChannel
