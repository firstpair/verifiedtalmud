import VerifiedTalmud.Catalog
/-! 26a:13–14. The first flag marks the aim of joining redemption to prayer, the second recitation at sunrise. Reciting at sunrise lets him join the blessing of redemption to the prayer, which is then said in daytime. The first flag marks the scrupulous (vatikin), the second the ideal time. Rabbi Yoḥanan says the vatikin finished the Shema with sunrise; others may pray until the end of the time in the mishna. Plain Rabbi Yoḥanan is rabbi-yochanan-b-napacha. -/
namespace Talmud.VatikinFinishWithSunrise
open Catalog

def paragraph13 : List String := ["גמ׳", "ורמינהו", "מצותה", "עם", "הנץ", "החמה", "כדי", "שיסמוך", "גאולה", "לתפלה", "ונמצא", "מתפלל", "ביום"]
def paragraph14 : List String := ["כי", "תניא", "ההיא", "לותיקין", "דא\"ר", "יוחנן", "ותיקין", "היו", "גומרים", "אותה", "עם", "הנץ", "החמה"]

def words : List String := paragraph13 ++ paragraph14
abbrev atSunrise (juxtapose sunrise : Bool) : Bool := juxtapose && sunrise
abbrev mustAtSunrise (vatikin ideal : Bool) : Bool := vatikin && ideal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["מצותה", "עם", "הנץ", "החמה"]) ∧
    (atSunrise j true = j ∧ atSunrise j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 4 = ["ותיקין", "היו", "גומרים", "אותה"]) ∧
    (mustAtSunrise false i = false ∧ mustAtSunrise true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.VatikinFinishWithSunrise
