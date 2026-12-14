import VerifiedTalmud.Catalog
/-! 4:4:9. The first flag says the object is the pedestal itself, the second that incense was burned before it. The pedestal is not annulled. One speaks of a case where incense was burned, the other where it was not: appurtenances are annulled only where none was burned. -/
namespace Talmud.PedestalNotAnnulled
open Catalog

def words : List String := ["רַב", "אָמַר.", "בִּימוֹס", "לֹא", "בָטֵל.", "הָא", "מְשַׁמְּשִׁין", "בָטְלוּ.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרַב.", "תַּמָּן", "אָמַר", "רַב", "שֵׁשֶׁת", "בְשֵׁם", "רַב.", "בְּשֶׁהִילְּכוּ", "לָהֶם", "הַמְהַלְּכִים", "בְּדֶרֶךְ", "אֲחֶרֶת.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵן.", "כָּאן", "בְּשֶׁקִּיטֵּר", "וְכָאן", "בְּשֶׁלֹּא", "קִיטֵּר.", "וַאֲפִילוּ", "תֵימַר.", "כָּאן", "וְכָאן", "בְּשֶׁקִּיטֵּר.", "רַב", "כְּדַעְתֵּיהּ.", "דְּרַב", "אָמַר.", "מִזּוֹ", "הַמַּתִּיךְ", "כּוֹס", "לָעֲבוֹדָה", "זָרָה", "נֶאֱסָר", "מִיָּד."]

abbrev annulled (isPedestal burned : Bool) : Bool := !isPedestal && !burned

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["רַב", "שֵׁשֶׁת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 3 = ["בִּימוֹס", "לֹא", "בָטֵל."]) ∧
    (annulled true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 5 = ["כָּאן", "בְּשֶׁקִּיטֵּר", "וְכָאן", "בְּשֶׁלֹּא", "קִיטֵּר."]) ∧
    (annulled false true = false ∧ annulled false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PedestalNotAnnulled
