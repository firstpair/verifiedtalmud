import VerifiedTalmud.Catalog
/-! 3:5:4. The first flag marks vinegar or what counts as vinegar, the second fish sauce or what counts as it. Either excludes the dish. Rebbi Yudah (written יודה) is the Tanna Rabbi Yehuda bar Il’ai. The flags are as before. Wine counts as vinegar, so a dish with wine is excluded even without fish sauce. -/
namespace Talmud.SpicesBarredByVinegarAndFishSauce
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "אוֹמֵר.", "לַכֹּל", "הוּא", "נוֹתֵן.", "חוּץ", "מִדָּבָר", "שֶׁיֶּשׁ", "בּוֹ", "חוֹמֶץ", "וָצִיר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה.", "מֶלַח", "בְּצִיר.", "יַיִן", "בְּחוֹמֶץ."]

abbrev excluded (vinegarLike brineLike : Bool) := vinegarLike || brineLike

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["חוּץ", "מִדָּבָר", "שֶׁיֶּשׁ", "בּוֹ", "חוֹמֶץ", "וָצִיר."]) ∧
    (excluded v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["מֶלַח", "בְּצִיר.", "יַיִן", "בְּחוֹמֶץ."]) ∧
    (excluded true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SpicesBarredByVinegarAndFishSauce
