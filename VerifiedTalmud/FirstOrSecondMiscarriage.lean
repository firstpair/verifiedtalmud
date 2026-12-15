import VerifiedTalmud.Catalog
/-! 9b:22–23. The first flag marks Rabbi Yehuda’s view, the second a miscarriage of twins. On the Rabbis’ view the second fetus causes the obligation, whatever the second flag. One might have thought Rabbi Yehuda concedes to the Rabbis for a woman who miscarried twins; the statement teaches that on his view the first fetus causes the obligation even then. -/
namespace Talmud.FirstOrSecondMiscarriage
open Catalog

def paragraph22 : List String := ["הפילה", "בתוך", "שמונים", "כו':", "כשתמצי", "לומר", "לדברי", "ר'", "יהודה", "ולד", "ראשון", "גורם", "ומולד", "ראשון", "מונה", "לדברי", "חכמים", "ולד", "שני", "גורם", "ומולד", "שני", "מונה"]
def paragraph23 : List String := ["כשתמצי", "לומר", "פשיטא", "הכי", "איתא", "מפלת", "תאומים", "איצטריך", "ליה", "ס\"ד", "אמינא", "במפלת", "תאומים", "מודה", "רבי", "יהודה", "לרבנן", "קמ\"ל"]

def words : List String := paragraph22 ++ paragraph23
abbrev firstCauses (yehudaView twins : Bool) : Bool := yehudaView || (twins && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 5 = ["לדברי", "חכמים", "ולד", "שני", "גורם"]) ∧
    (firstCauses false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["במפלת", "תאומים", "מודה", "רבי", "יהודה", "לרבנן"]) ∧
    (firstCauses true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FirstOrSecondMiscarriage
