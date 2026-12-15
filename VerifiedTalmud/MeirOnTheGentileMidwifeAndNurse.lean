import VerifiedTalmud.Catalog
/-! 26a:11. The first flag says the case is nursing, the second that other women stand over her. Nursing is forbidden, as she might smear poison where no one sees. Where others stand over the midwife one might have said Rabbi Meir agrees with the Rabbis; the mishna teaches that he forbids it too. The model records the hypothesis the Gemara rejects. -/
namespace Talmud.MeirOnTheGentileMidwifeAndNurse
open Catalog

def words : List String := ["ואי", "אשמעינן", "מניקה", "בההיא", "קאמר", "רבי", "מאיר", "דאסור", "משום", "דשייפא", "ליה", "סם", "לדד", "מאבראי", "וקטלא", "ליה", "אבל", "מילדת", "דלא", "אפשר", "היכא", "דאחרות", "עומדות", "על", "גבה", "אימא", "מודי", "להו", "לרבנן", "צריכא"]

abbrev meirForbids (nursing othersPresent : Bool) : Bool := nursing || !othersPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["בההיא", "קאמר", "רבי", "מאיר", "דאסור"]) ∧
    (meirForbids true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 4 = ["אימא", "מודי", "להו", "לרבנן"]) ∧
    (meirForbids false o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MeirOnTheGentileMidwifeAndNurse
