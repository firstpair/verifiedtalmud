import VerifiedTalmud.Catalog
/-! 2:8:3. Use the catalog’s short Rabbi Yose attribution. The wording records silence and supplies no patronymic. Compare the repeated response without inferring approval from silence. -/
namespace Talmud.SilenceTowardBothGroups
open Catalog

def words : List String := ["יְהוּדָה", "בְּרִיבִי", "עָאַל", "לִכְנִישְׁתָּא.", "שְׁבַק", "סַנְדָּלוֹי", "וְאָזְלִין.", "אֲמַר.", "אִילּוּ", "לָא", "אָזְלִית", "לִכְנִישְׁתָּא", "לָא", "אָזְלוֹן", "סַנְדָּלַיי.", "רִבִּי", "יוֹסֵי", "הֲוָה", "יָתִיב", "מַתְנֵי", "וְעַל", "מִיתָא.", "מָן", "דְּקָם", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם.", "וּמָן", "דִּיתִיב", "לֵיהּ", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם."]

abbrev toStanding := (words.drop 24).take 4
abbrev toSeated := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 7 = ["רִבִּי", "יוֹסֵי", "הֲוָה", "יָתִיב", "מַתְנֵי", "וְעַל", "מִיתָא."] ∧
     (words.drop 22).take 6 = ["מָן", "דְּקָם", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם."]) ∧
    (toStanding = ["לֹא","אָמַר","לֵיהּ","כְּלוּם."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 13 = ["מָן", "דְּקָם", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם.", "וּמָן", "דִּיתִיב", "לֵיהּ", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם."]) ∧
    (toStanding = toSeated.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilenceTowardBothGroups
