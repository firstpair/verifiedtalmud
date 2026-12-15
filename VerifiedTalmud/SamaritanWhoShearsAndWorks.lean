import VerifiedTalmud.Catalog
/-! 57a:6–7. The flags mark that he shears it and that he works it. Rabbi Ḥiyya bar Abba in the name of Rabbi Yoḥanan: he is believed when he himself shears and works the animal, which he would not do to a firstborn. The flags mark that his own conduct shows reliance and that his expertise in discharges is doubted. The ruling is needed only because one might have said Samaritans are not expert in such discharges. -/
namespace Talmud.SamaritanWhoShearsAndWorks
open Catalog

def paragraph6 : List String := ["נאמנין", "על", "הבהמה", "וכו'", "והא", "לית", "להו", "ולפני", "עור", "לא", "תתן", "מכשול", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "בגוזז", "ועובד"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "לא", "בקיאי", "בטינוף", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7
abbrev credible (shears works : Bool) : Bool := shears && works
abbrev neededToTeach (relianceShown expertiseDoubted : Bool) : Bool := relianceShown && expertiseDoubted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 13).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  false

theorem textualCase (g w : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 2 = ["בגוזז", "ועובד"]) ∧
    (credible g w = true ↔ g = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

theorem consequence (r e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["מהו", "דתימא", "לא", "בקיאי", "בטינוף"]) ∧
    (neededToTeach r e = true → e = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

end Talmud.SamaritanWhoShearsAndWorks
