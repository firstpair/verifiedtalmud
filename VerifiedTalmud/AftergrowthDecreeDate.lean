import VerifiedTalmud.Catalog
/-! 5:2:4. A true flag places the teaching before the decree on aftergrowths. A true flag treats the prohibition as biblical. Rabbi Yoḥanan’s retort precedes this remark. -/
namespace Talmud.AftergrowthDecreeDate
open Catalog

def words : List String := ["רִבִּי", "אִימִּי", "בָּעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "מַתְנִיתָא", "עַד", "שֶׁלֹּא", "גָזְרוּ", "עַל", "הַסְּפִחִין.", "אָמַר", "לֵיהּ", "וְכִי", "בָּעֲלִיָיה", "הָיִית.", "סָבַר", "רִבִּי", "אִימִּי", "[מֵימַר]", "אִיסּוּר", "סְפִחִין", "תּוֹרָה."]

abbrev early (beforeDecree : Bool) := beforeDecree
abbrev datable (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["מַתְנִיתָא", "עַד", "שֶׁלֹּא", "גָזְרוּ", "עַל", "הַסְּפִחִין."]) ∧
    (early b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["אִיסּוּר", "סְפִחִין", "תּוֹרָה."]) ∧
    (datable t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AftergrowthDecreeDate
