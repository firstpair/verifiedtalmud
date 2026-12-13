import VerifiedTalmud.Catalog
/-! 19:1:5. The two cases cited in support of Rabbi Yirmeya’s ruling reduce to a single question about the presence of a human partition, irrespective of intent. A narrower test requiring intent would differ from the reported rule precisely when the people formed the partition unintentionally. -/
namespace Talmud.IntentAndTheTemporaryPassage
open Catalog

def words : List String := ["בִּימֵי", "רִבִּי", "יִרְמְיָה", "אִנְשׁוֹן", "מַפְתְּחֵייהּ", "דְּסִדְרָא", "רוֹבָה.", "אֲתוֹן", "ושְׁאֲלוֹן", "לֵיהּ.", "אֲמַר", "לוֹן.", "כַּד", "תֶּחֱמוֹן", "שִׁטְפָא", "עֲבַר", "אַיְיתִינוֹן", "דֶּרֶךְ", "חוֹלָה.", "חֵיילֵיהּ", "דְּרִבִּי", "יִרְמְיָה", "מֵהָדָא.", "כָּל", "חוֹלָה", "שֶׁנַּעֲשִׂית", "בֵּין", "לְדַעַת", "בֵּין", "שֶׁלֹּא", "לְדַעַת", "הֲרֵי", "זוֹ", "חוֹלָה."]

def qualifies (formedWall intent : Bool) := (formedWall && intent) || (formedWall && !intent)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (e i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 23).take 11 = ["כָּל", "חוֹלָה", "שֶׁנַּעֲשִׂית", "בֵּין", "לְדַעַת", "בֵּין", "שֶׁלֹּא", "לְדַעַת", "הֲרֵי", "זוֹ", "חוֹלָה."]) ∧
    (qualifies e i = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (e i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 4 = ["חֵיילֵיהּ", "דְּרִבִּי", "יִרְמְיָה", "מֵהָדָא."] ∧
     (words.drop 26).take 5 = ["בֵּין", "לְדַעַת", "בֵּין", "שֶׁלֹּא", "לְדַעַת"]) ∧
    (qualifies e i ≠ (e && i) ↔ e = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.IntentAndTheTemporaryPassage
