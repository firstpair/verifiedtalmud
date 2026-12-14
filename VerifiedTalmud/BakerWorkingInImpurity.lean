import VerifiedTalmud.Catalog
/-! 4:10:5. The first flag marks a baker working in impurity, the second that the task handles the bread before it is finished. Rebbi Immi (רבי אמי, catalogued as Rabbi Ammi) rules it forbidden. The flags are as before. Sprinkling is forbidden in the same way. -/
namespace Talmud.BakerWorkingInImpurity
open Catalog

def words : List String := ["הוֹרֵי", "רִבִּי", "אִמִּי.", "לִרְדּוֹת", "עִמּוּ", "אָסוּר.", "וְדִכְוָותָהּ.", "לִזְלוֹף", "עִמּוֹ", "אָסוּר."]

abbrev mayAssist (impureBaker touchesDough : Bool) : Bool := !(impureBaker && touchesDough)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["הוֹרֵי", "רִבִּי", "אִמִּי."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 3 = ["לִרְדּוֹת", "עִמּוּ", "אָסוּר."]) ∧
    (mayAssist true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 3 = ["לִזְלוֹף", "עִמּוֹ", "אָסוּר."]) ∧
    (mayAssist b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BakerWorkingInImpurity
