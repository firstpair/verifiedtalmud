import VerifiedTalmud.Catalog
/-! 10:1:17. Record the chain of report. Rabbi Meir is the holder of the view, not a link in the report. The chain has one link. -/
namespace Talmud.LoanDecidesAttribution
open Catalog

def words : List String := ["הָאוֹנֵס", "וְהַמְּפַתֶּה", "וְהַמּוֹצִיא", "שֵׁם", "רַע.", "רַב", "יְהוּדָה", "אָמַר", "רַב", "דְּרִבִּי", "מֵאִיר", "הִיא", "דְּרִבִּי", "מֵאִיר", "אָמַר", "בְּמַלְוֶה", "הַדָּבָר", "תָּלוּי."]

abbrev source (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rav» then decide ((words.drop 7).take 2 = ["אָמַר", "רַב"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מֵאִיר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["רַב", "יְהוּדָה", "אָמַר", "רַב", "דְּרִבִּי", "מֵאִיר", "הִיא"]) ∧
    (source «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["דְּרִבִּי", "מֵאִיר", "אָמַר", "בְּמַלְוֶה", "הַדָּבָר", "תָּלוּי."]) ∧
    (source «rav» = none ∧ source «rav-yehudah-b-yechezkel» ≠ source «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanDecidesAttribution
