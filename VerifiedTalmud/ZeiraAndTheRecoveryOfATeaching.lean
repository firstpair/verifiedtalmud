import VerifiedTalmud.Catalog
/-! 1:8:12. Rabbi Zeira distinguishes recalling a previously held teaching from deriving it directly from a source. If either study or recovery supplies the ruling, evidence of recovery matters precisely when no independent derivation has been given. An example where the ruling is accepted after an earlier teaching is recalled cannot alone show whether there was also an independent derivation. The two explanations agree on the decision. -/
namespace Talmud.ZeiraAndTheRecoveryOfATeaching
open Catalog

def words : List String := ["רִבִּי", "זְעוּרָה", "בְשֵׁם", "שְׁמוּאֵל.", "אֵין", "מוֹרִין", "לֹא", "מִן", "הַהֲלָכוֹת", "וְלֹא", "מִן", "הָאֲגָדוֹת", "ולֹא", "מִן", "הַתּוֹסָפוֹת", "אֶלָּא", "מִן", "הַתַּלְמוּד.", "וְהָא", "תַנָּא", "רִבִּי", "חֲלַפְתַּא", "בֶּן", "שָׁאוּל.", "הִיא", "שְׁנֵי", "מֵינֵי", "חִיטִּין", "הִיא", "שְׁנֵי", "מֵינֵי", "שְׂעוֹרִין.", "אָמַר", "רִבִּי", "זְעוּרָה.", "כָּךְ", "הָיְתָה", "הֶלָכָה", "בְיָדָם", "וּשְׁכָיחוּהָ.", "הִיא", "שְׁנֵי", "מֵינֵי", "חִיטִּין", "הִיא", "שְׁנֵי", "מֵינֵי", "שְׂעוֹרִין.", "וְהָא", "תַנִּינָן.", "הַמַּחֲלִיק", "בְּצָלִים", "לַחִים", "לַשּׁוּק", "וּמְקַיֵּים", "יְבֵישִׁין", "לַגּוֹרֶן.", "אִית", "לָךְ", "מֵימַר.", "שׁוּק", "וְגוֹרֶן.", "כָּךְ", "הָיְתָה", "הֶלָכָה", "בְיָדָם", "וּשְׁכָיחוּהָ."]

def supported (study remembered : Bool) := study || remembered

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 20).take 4 = ["רִבִּי", "חֲלַפְתַּא", "בֶּן", "שָׁאוּל."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 4).take 14 = ["אֵין", "מוֹרִין", "לֹא", "מִן", "הַהֲלָכוֹת", "וְלֹא", "מִן", "הָאֲגָדוֹת", "ולֹא", "מִן", "הַתּוֹסָפוֹת", "אֶלָּא", "מִן", "הַתַּלְמוּד."] ∧
     (words.drop 35).take 5 = ["כָּךְ", "הָיְתָה", "הֶלָכָה", "בְיָדָם", "וּשְׁכָיחוּהָ."]) ∧
    (supported s false ≠ supported s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 24).take 8 = ["הִיא", "שְׁנֵי", "מֵינֵי", "חִיטִּין", "הִיא", "שְׁנֵי", "מֵינֵי", "שְׂעוֹרִין."] ∧
     (words.drop 60).take 2 = ["שׁוּק", "וְגוֹרֶן."] ∧
     (words.drop 35).take 5 = ["כָּךְ", "הָיְתָה", "הֶלָכָה", "בְיָדָם", "וּשְׁכָיחוּהָ."]) ∧
    ((∃ s, supported s true = true ∧ s = false) ∧ (∃ s, supported s true = true ∧ s = true) ∧ (¬ ∃ f : Bool → Bool, ∀ s, f (supported s true) = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨⟨false,rfl,rfl⟩, ⟨true,rfl,rfl⟩, ?_⟩; rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.ZeiraAndTheRecoveryOfATeaching
