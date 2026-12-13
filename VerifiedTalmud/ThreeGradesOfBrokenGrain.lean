import VerifiedTalmud.Catalog
/-! 2:1:10. Using Rabbi Yona’s three grades, a batch averages exactly three pieces per kernel just when the two-part and four-part kernels are equally numerous. More than four pieces per kernel on average cannot be represented by these three grades alone. This marks a boundary for Rabbi Yose’s question without deciding the flour classification. -/
namespace Talmud.ThreeGradesOfBrokenGrain
open Catalog

def words : List String := ["תַּמָּן", "אָמַר", "רִבִּי", "יוֹנָה.", "חִילְקָא", "לִשְׁנַיִם.", "טְרַגִיס", "לִשְׁלֹשָׁה.", "טִיסָנֵי", "לְאַרְבָּעָה.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בָּעֵי.", "מִיכָּן", "וָהֶילַךְ", "קְמָחִין", "הֵן.", "אֵין", "צָרִיךְ", "לָבוּר", "אֶת", "הַסּוֹלֶת", "מִתּוֹכָן."]

def pieces (halka tragos tisana : Nat) := 2*halka + 3*tragos + 4*tisana

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹנָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 10).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (h g t : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 4).take 6 = ["חִילְקָא", "לִשְׁנַיִם.", "טְרַגִיס", "לִשְׁלֹשָׁה.", "טִיסָנֵי", "לְאַרְבָּעָה."]) ∧
    (pieces h g t = 3*(h+g+t) ↔ h = t) := by
  refine ⟨by decide, ?_⟩
  unfold pieces
  omega

theorem consequence (n h g t p : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 10).take 9 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בָּעֵי.", "מִיכָּן", "וָהֶילַךְ", "קְמָחִין", "הֵן."]) ∧
    (n = h+g+t → 4*n < p → pieces h g t ≠ p) := by
  refine ⟨by decide, ?_⟩
  unfold pieces
  omega

end Talmud.ThreeGradesOfBrokenGrain
