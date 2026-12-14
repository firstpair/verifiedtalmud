import VerifiedTalmud.Catalog
/-! 10:5:3. The flag marks a sale that preceded the liens. Rabbi Mana is taken as the later one, a contemporary of this Rabbi Yose. Number the days of the sale and of the marriages. -/
namespace Talmud.FieldsBoughtBeforeTheLiens
open Catalog

def words : List String := ["כְּהָדָא.", "קְרֵיבִין", "דְּרִבִּי", "יוֹסֵי", "זְבָנִין", "חַקְלְוָון", "מִן", "אִילֵּין", "דְּבַר", "תַּפְקָן.", "אָזְלוֹן", "אִילֵּין", "דְּבַר", "תַּפְקָן", "וְנׇסְבִין", "לְהוֹן", "נָשִׁין.", "אַעֲלוֹן", "לְהוֹן", "שְׁקִיעִין.", "אֲתוֹן", "בָּעֵיי", "מִתְגָּרַיָיא", "בִקְרִיבֵי", "דְּרִבִּי", "יוֹסֵי.", "אֲמַר", "לוֹן", "רִבִּי", "מָנָא.", "אֲנָא", "יְדַע", "כַּד", "זְבַנְתּוֹן", "אִילֵּין", "חַקְלְוָותָא", "לֹא", "הֲווֹ", "אִילֵּין", "שְׁקִיעַיָּא", "קֳדָמֵיכוֹן."]

abbrev lienReachesField (soldBeforeLien : Bool) := !soldBeforeLien

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 28).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 36).take 5 = ["לֹא", "הֲווֹ", "אִילֵּין", "שְׁקִיעַיָּא", "קֳדָמֵיכוֹן."]) ∧
    (lienReachesField s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (sale marriage : Nat) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 10).take 7 = ["אָזְלוֹן", "אִילֵּין", "דְּבַר", "תַּפְקָן", "וְנׇסְבִין", "לְהוֹן", "נָשִׁין."]) ∧
    (sale < marriage → ¬ marriage < sale) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FieldsBoughtBeforeTheLiens
