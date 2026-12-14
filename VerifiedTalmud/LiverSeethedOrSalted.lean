import VerifiedTalmud.Catalog
/-! 10:6:4–5. Code the rain-fed kind as 0 and the irrigated kind as 1. Rabbi Yose reports the earlier assumption and the inference from Rav Huna’s saying. The flag marks the version in which he salted it rather than seethed it. -/
namespace Talmud.LiverSeethedOrSalted
open Catalog

def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "הֲוֵינָן", "סָבְרִין", "מֵימַר", "שֶׁל", "בַּעַל", "בּוֹלֵעַ", "מִן", "מַה", "דְאָמַר", "רַב", "הוּנָא", "סַב", "מִן", "אִיבָּהּ", "וְהַב", "לִפְלוּפָהּ.", "הָדָא", "אָמְרָה", "שֶׁל", "שַׁקִּי", "בוֹלֵעַ."]
def paragraph5 : List String := ["רִבִּי", "יִרְמְיָה", "בָּעֵי", "שְׁלָקָהּ", "בְּחָלָב", "מַהוּ.", "רִבִּי", "זְעִירָא", "לֹא", "אָכַל", "כָּבֵד", "מִיָּמָיו.", "שְׁלָקָהּ", "רִבִּי", "בָּא", "וְאוֹכְלָה", "לֵיהּ.", "וְאִית", "דְּאָמַר", "מְלָחָהּ", "רִבִּי", "בָּא", "וְאוֹכְלָה", "לֵיהּ."]

def words : List String := paragraph4 ++ paragraph5
abbrev absorber (afterInference : Bool) : Nat := if afterInference then 1 else 0
abbrev served (_salted : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 13).take 1 = ["הוּנָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 25).take 1 = ["יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 31).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-abba» then decide ((words.drop 37).take 5 = ["רִבִּי", "בָּא", "וְאוֹכְלָה", "לֵיהּ.", "וְאִית"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 3 = ["שֶׁל", "בַּעַל", "בּוֹלֵעַ"] ∧
     (words.drop 21).take 3 = ["שֶׁל", "שַׁקִּי", "בוֹלֵעַ."]) ∧
    (absorber true ≠ absorber false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 36).take 5 = ["שְׁלָקָהּ", "רִבִּי", "בָּא", "וְאוֹכְלָה", "לֵיהּ."] ∧
     (words.drop 43).take 5 = ["מְלָחָהּ", "רִבִּי", "בָּא", "וְאוֹכְלָה", "לֵיהּ."]) ∧
    (served s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LiverSeethedOrSalted
