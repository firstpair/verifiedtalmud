import VerifiedTalmud.Catalog
/-! 78a:1–2. The flags mark Rabbi Yehuda’s view and that the fit blood is a minority. Rabbi Yehuda says blood does not nullify blood. The flags mark Rabbi Eliezer’s view and that the priest consulted before presenting. רבי אליעזר in the mishna is Rabbi Eliezer ben Hyrcanus. He validates it, and on the mishna’s rule presenting without consulting is valid too. -/
namespace Talmud.YehudaOnMixedBloods
open Catalog

def paragraph1 : List String := ["רבי", "יהודה", "אומר", "אין", "דם", "מבטל", "דם"]
def paragraph2 : List String := ["נתערב", "בדם", "פסולין", "ישפך", "לאמה", "בדם", "התמצית", "ישפך", "לאמה", "רבי", "אליעזר", "מכשיר", "אם", "לא", "נמלך", "ונתן", "כשר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullified (yehudaView fitMinority : Bool) : Bool := fitMinority && !yehudaView
abbrev validAfterUnfit (eliezerView consulted : Bool) : Bool := eliezerView && !consulted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "אין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 3 = ["רבי", "אליעזר", "מכשיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["אין", "דם", "מבטל", "דם"]) ∧
    (nullified true m = false ∧ nullified false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 7 = ["רבי", "אליעזר", "מכשיר", "אם", "לא", "נמלך", "ונתן"]) ∧
    (validAfterUnfit true false = true ∧ validAfterUnfit e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YehudaOnMixedBloods
