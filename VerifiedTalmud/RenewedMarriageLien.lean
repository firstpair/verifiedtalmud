import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 8:11:2. Zeira reports that on remarriage a renewed contract shifts the lien from the first estate to the present husband’s assets.
MODEL: Compare full coverage by the named pool only. Ignore other debts, priority and collection procedure.
-/
namespace Talmud.RenewedMarriageLien
open Catalog

def test (v : Person) (renewed : Prop) (first present debt : Nat) := v=«rav-zera» ∧ (renewed ∧ debt≤present ∨ ¬renewed ∧ debt≤first)

def attribution2 : List String := ["הלכה:", "לֹא", "יֹאמַר", "לָהּ", "הֲרֵי", "כְתוּבָּתֵיךְ", "כול׳.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "כּוֹנֵס", "וּמְגָרֵשׁ", "וּמַחֲזִיר", "וְהִיא", "שׁוֹבֶרֶת", "לָהּ", "כְּתוּבָּתָהּ.", "אָמַר", "רִבִּי", "יוֹסֵה.", "לִצְדָדִין", "הִיא", "מַתְנִיתָא.", "אוֹ", "שׁוֹבֶרֶת", "לוֹ", "כְּתוּבָּתָהּ.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הַמְנוּנָא.", "כְּנָסָהּ", "וְגֵירְשָׁהּ", "וְהֶחֱזִירָהּ.", "אִם", "חִידֵּשׁ", "לָהּ", "כְּתוּבָּה", "כְּתוּבָּתָהּ", "עַל", "נְכָסָיו.", "וְאִם", "לָאו", "כְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב", "חִסְדָּא.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "הַמְגָרֵשׁ", "אֶת", "הָאִשָּׁה", "וְהֶחֱזִירָהּ", "עַל", "מְנָת", "כְּתוּבָּתָהּ", "הָרִאשׁוֹנָה", "הֶחֱזִירָהּ.", "סוֹף", "דָּבָר", "עַד", "שֶׁיִּכְנוֹס", "וִיגָרֵשׁ", "וְיַחֲזִיר.", "דְּרֻבָּא", "אָתָא", "מֵימָר", "לָךְ.", "אֲפִילוּ", "כְּנָסָהּ", "וְגֵירְשָׁהּ", "וְהֶחֱזִירָהּ.", "אִם", "חִידֵּשׁ", "לָהּ", "כְּתוּבָּה", "כְּתוּבָּתָהּ", "עַל", "נְכָסָיו.", "וְאִם", "לָאו", "כְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 18).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «hamnuna-ketubah-zeira» then decide ((attribution2.drop 30).take 2 = ["רַב", "הַמְנוּנָא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution2.drop 49).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rav-chisda» then decide ((attribution2.drop 54).take 2 = ["רַב", "חִסְדָּא."]) else
  false

theorem criterion (f p d : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «hamnuna-ketubah-zeira» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-chisda» = true) ∧
    (test «rav-zera» True f p d ∧ ¬test «rav-zera» False f p d ↔ f<d ∧ d≤p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f p : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «hamnuna-ketubah-zeira» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rav-chisda» = true) ∧
    ((∀ d, test «rav-zera» False f p d ↔ test «rav-zera» True f p d) ↔ f=p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have a := h f
    have b := h p
    simp [test] at * <;> omega
  · intro h d
    simp [test,h]

end Talmud.RenewedMarriageLien
