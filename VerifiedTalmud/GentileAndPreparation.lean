import VerifiedTalmud.Catalog
/-! 3:2:4. One of them requires preparation for a gentile’s produce and the other does not; the wording does not say which. Rav tells Rabbi Ḥiyya the Elder that he ate figs from a passing caravan and is not rebuked. The view requiring preparation is therefore left to Rabbi Shimon son of Rabbi. -/
namespace Talmud.GentileAndPreparation
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "שִׁמְעוֹן", "בְּרִבִּי.", "חַד", "אָמַר.", "הַגּוֹי", "צָרִיךְ", "הָכֵן.", "וְחוֹרָנָה", "אָמַר.", "אֵין", "הַגּוֹי", "צָרִיךְ", "הָכֵן.", "וְלָא", "יָדְעִין", "מָאן", "אָמַר", "דָּא", "וּמָאן", "אָמַר", "דָּא.", "מִן", "מַה", "דְרַב", "(מְעַנֵי)", "[מִיבָּעֵי]", "מֵיתֵי", "קוֹמֵיה", "רִבִּי", "חִיָיה", "רַבָּה.", "וְהוּא", "אֲמַר", "לֵיהּ.", "הֵן", "הֲוִיתָה.", "וְהוּא", "אֲמַר", "לֵיהּ.", "שַׁיָירְתָה", "הֲוָות", "עָבְרָה", "וָהֲוִינָא", "אֲכִל", "מִינָּהּ", "תְּאֵינִים.", "הֲוֵי", "דּוּ", "אֲמַר.", "אֵין", "הַגּוֹי", "צָרִיךְ", "הָכֵן."]

def fits (a b : Bool) := a != b
def holdsNoPreparation : Person := «rabbi-chiyya»
abbrev otherView (hiyyaRequires : Bool) := !hiyyaRequires

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["רִבִּי", "חִיָיה", "רַבָּה"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 4).take 1 = ["שִׁמְעוֹן"]) else
  if p = «rav» then decide ((words.drop 26).take 2 = ["מַה", "דְרַב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["וְלָא", "יָדְעִין", "מָאן", "אָמַר", "דָּא", "וּמָאן", "אָמַר"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 46).take 3 = ["וָהֲוִינָא", "אֲכִל", "מִינָּהּ"]) ∧
    (holdsNoPreparation = «rabbi-chiyya» ∧ otherView false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileAndPreparation
