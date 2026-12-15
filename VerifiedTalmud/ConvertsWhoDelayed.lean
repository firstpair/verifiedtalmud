import VerifiedTalmud.Catalog
/-! 48b:16. The first flag marks delay before converting, the second conversion. They are punished for having waited. The flags are as before. Boaz’s blessing to Ruth promises full reward to one who came to take refuge; one who did not delay is not punished. Plain Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.ConvertsWhoDelayed
open Catalog

def words : List String := ["אחרים", "אומרים", "מפני", "ששהו", "עצמם", "להכנס", "תחת", "כנפי", "השכינה", "אמר", "ר'", "אבהו", "ואיתימא", "ר'", "חנינא", "מאי", "קראה", "(רות", "ב,", "יב)", "ישלם", "ה'", "פעלך", "ותהי", "משכורתך", "שלמה", "מעם", "ה'", "אלהי", "ישראל", "אשר", "באת", "לחסות", "וגומר:"]

abbrev punished (delayed converted : Bool) : Bool := delayed && converted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 11).take 2 = ["אבהו", "ואיתימא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 14).take 3 = ["חנינא", "מאי", "קראה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 7 = ["מפני", "ששהו", "עצמם", "להכנס", "תחת", "כנפי", "השכינה"]) ∧
    (punished d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 30).take 3 = ["אשר", "באת", "לחסות"]) ∧
    (punished false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertsWhoDelayed
