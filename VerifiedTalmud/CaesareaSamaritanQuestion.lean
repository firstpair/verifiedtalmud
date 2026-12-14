import VerifiedTalmud.Catalog
/-! 5:4:9. Treat Rabbi Yose’s question as a proposed implication from permitting interest to disregarding the dough offering. With concern for the dough offering observed, the proposed implication would require denying the permission to lend at interest. -/
namespace Talmud.CaesareaSamaritanQuestion
open Catalog

def words : List String := ["בָּעוּן", "מֵרִבִּי", "אַבָּהוּ.", "חָלוּט", "שֶׁלָּהֶן", "מָהוּ.", "אָמַר", "לוֹן.", "הַלְוַאי", "הָיִינוּ", "יְכוֹלִין", "לוֹסַר", "גַּם", "מֵימֵיהֶן.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "כּוּתָאֵי", "דְקַיְסָרִין", "מוּתָּר", "לְהַלְווֹתָן", "בָּרִיבִּית.", "רִבִּי", "יוֹסֵי", "בָּעֵי.", "מֵעַתָּה", "לֹא", "נָחוּשּׁ", "לְחַלָּתָן.", "וָנָן", "חֲמֵיי", "רַבָּנִן", "חֲשָׁשׁוּן."]

abbrev implicationHolds (creditAllowed concern : Bool) := !creditAllowed || !concern

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 27).take 1 = ["יוֹסֵי"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 21).take 5 = ["כּוּתָאֵי", "דְקַיְסָרִין", "מוּתָּר", "לְהַלְווֹתָן", "בָּרִיבִּית."] ∧
     (words.drop 29).take 4 = ["מֵעַתָּה", "לֹא", "נָחוּשּׁ", "לְחַלָּתָן."]) ∧
    (implicationHolds a c = false ↔ a = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 33).take 4 = ["וָנָן", "חֲמֵיי", "רַבָּנִן", "חֲשָׁשׁוּן."]) ∧
    (implicationHolds a true = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CaesareaSamaritanQuestion
