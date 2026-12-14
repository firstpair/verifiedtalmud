import VerifiedTalmud.Catalog
/-! 7:1:7–8. Count melog slaves and iron-sheep slaves. Generation one is the offspring of the animals received from the gentile and generation two their offspring. -/
namespace Talmud.IronSheepOffspring
open Catalog

def paragraph7 : List String := ["רִבִּי", "חִיָיה", "בַּר", "אָדָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "מַהוּ", "עַבְדֵי", "מְלוֹג.", "אָמַר", "לֵיהּ.", "כְּמַה", "דְאַתְּ", "אָמַר.", "מְלִיג.", "מְלִיג."]
def paragraph8 : List String := ["תַּמָּן", "תַּנִּינָן", "הַמְּקַבֵּל", "צֹאן", "בַּרְזֶל", "מִן", "הַגּוֹי.", "הַוְולָדוֹת", "[פְּטוּרִין].", "וְולָדֵי", "וְולָדוֹת", "חַיָיבִין.", "רִבִּי", "יִרְמְיָה", "בָּעֵי.", "תַּמָּן", "אַתְּ", "אָמַר.", "הַוְולָדוֹת", "לָרִאשׁוֹן.", "וְהָכָא", "אַתְּ", "אָמַר.", "הַוְולָדוֹת", "לַשֵּׁינִי.", "אָמַר", "רִבִּי", "יוֹסָה.", "תַּמָּן", "עַל", "יְדֵי", "שֶׁעִיקָּרוֹ", "לָרִאשׁוֹן", "הַוְולָדוֹת", "לָרִאשׁוֹן.", "בְּרָם", "הָכָא", "עַל", "יְדֵי", "שֶׁעִיקָּרוֹ", "לַשֵּׁינִי", "הַוְולָדוֹת", "לַשֵּׁינִי."]

def words : List String := paragraph7 ++ paragraph8
abbrev exempt (generation : Nat) := decide (generation ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 31).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase (m z : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 8).take 3 = ["מַהוּ", "עַבְדֵי", "מְלוֹג."]) ∧
    (m = 1 → z = 1 → m + z = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 25).take 5 = ["הַוְולָדוֹת", "[פְּטוּרִין].", "וְולָדֵי", "וְולָדוֹת", "חַיָיבִין."]) ∧
    (exempt 1 = true ∧ exempt 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronSheepOffspring
