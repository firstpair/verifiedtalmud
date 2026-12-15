import VerifiedTalmud.Catalog
/-! 2:6:2. Ithream, the sixth son, born to Eglah; the model notes that David had six wives at Hebron, within a limit of eighteen. Rav Kahana, who says this, is left unnamed by convention. Read as twice as many added to the six: 6 + 6 + 6 = 18, the number the Jerusalem Talmud takes as the king’s limit. -/
namespace Talmud.SixthSonByEglah
open Catalog

def words : List String := ["הלכה:", "לֹא", "יַרְבֶּה", "לּוֹ", "נָשִׁים", "כול׳.", "רַב", "כַּהֲנָא", "אָמַר.", "עַל", "שֵׁם", "הַשִּׁשִּׁי", "יִתְרְעָם", "לְעֶגְלָה.", "וּמַה", "כְתִיב", "תַּמָּן.", "וְאִם", "מְעָט", "וְאוֹסִיפָה", "לְּךָ", "כָּהֵנָּה", "וְכָהֵנָּה."]

abbrev wivesLimit (had : Nat) : Bool := decide (had ≤ 18)
abbrev doubled (n : Nat) : Nat := n + n + n

def inPassage (p : Person) : Bool :=
  if p = «ithream» then decide ((words.drop 12).take 1 = ["יִתְרְעָם"]) else
  if p = «eglah» then decide ((words.drop 13).take 1 = ["לְעֶגְלָה."]) else
  false

theorem textualCase  :
    (inPassage «ithream» = true ∧
     inPassage «eglah» = true ∧
     (words.drop 9).take 5 = ["עַל", "שֵׁם", "הַשִּׁשִּׁי", "יִתְרְעָם", "לְעֶגְלָה."]) ∧
    (wivesLimit 6 = true ∧ wivesLimit 19 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «ithream» = true ∧
     inPassage «eglah» = true ∧
     (words.drop 17).take 6 = ["וְאִם", "מְעָט", "וְאוֹסִיפָה", "לְּךָ", "כָּהֵנָּה", "וְכָהֵנָּה."]) ∧
    (doubled 6 = 18 ∧ doubled n = 3 * n) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  omega

end Talmud.SixthSonByEglah
