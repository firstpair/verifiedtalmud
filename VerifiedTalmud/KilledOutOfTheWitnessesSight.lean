import VerifiedTalmud.Catalog
/-! 9:6:4. The flags mark a killing, witnesses who saw it, and a warning. Rav explains the Mishnah of a crime committed out of the witnesses’ sight; he cannot be executed and goes to the cell. The flags are as before. Rebbi Yose ben Ḥanina explains it of one who could not receive a warning, so even with witnesses he is not executed. -/
namespace Talmud.KilledOutOfTheWitnessesSight
open Catalog

def words : List String := ["רַב", "אָמַר.", "בְּמִפְּנִים", "עֵדָיו", "הִיא", "מַתְנִיתָא.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אָמַר.", "בְּשֶׁאֵינוֹ", "יָכוֹל", "לְקַבֵּל", "הַתְרָיָיה."]

abbrev executable (witnessesSaw warned : Bool) : Bool := witnessesSaw && warned
abbrev toCell (killed witnessesSaw warned : Bool) : Bool := killed && !executable witnessesSaw warned

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 6).take 5 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אָמַר."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 6 = ["רַב", "אָמַר.", "בְּמִפְּנִים", "עֵדָיו", "הִיא", "מַתְנִיתָא."]) ∧
    (toCell true false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 9 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "אָמַר.", "בְּשֶׁאֵינוֹ", "יָכוֹל", "לְקַבֵּל", "הַתְרָיָיה."]) ∧
    (toCell true s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KilledOutOfTheWitnessesSight
