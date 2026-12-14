import VerifiedTalmud.Catalog
/-! 16b:10–11. The baraita derives judges and officers for every tribe and for every city; counting one body of judges and one of officers each, twelve tribes and c cities give 24 + 2c bodies. He reads “for your tribes, and they shall judge” as a mitzva that a tribe’s court judge its own tribe. Rabban Shimon ben Gamliel, speaking with Rabbi Yehuda in a baraita, is taken to be Rabban Shimon ben Gamliel II. The first flag is that the litigants are of the court’s tribe; the second that the court is a tribal court. -/
namespace Talmud.JudgesForEveryTribe
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "מניין", "שמעמידין", "שופטים", "לישראל", "תלמוד", "לומר", "(דברים", "טז,", "יח)", "שופטים", "תתן", "שוטרים", "לישראל", "מניין", "תלמוד", "לומר", "שוטרים", "תתן", "שופטים", "לכל", "שבט", "ושבט", "מניין", "תלמוד", "לומר", "שופטים", "לשבטיך", "שוטרים", "לכל", "שבט", "ושבט", "מניין", "ת\"ל", "שוטרים", "לשבטיך"]
def paragraph11 : List String := ["שופטים", "לכל", "עיר", "ועיר", "מניין", "ת\"ל", "שופטים", "לשעריך", "שוטרים", "לכל", "עיר", "ועיר", "מניין", "ת\"ל", "שוטרים", "לשעריך", "רבי", "יהודה", "אומר", "אחד", "ממונה", "על", "כולן", "שנאמר", "תתן", "לך", "רשב\"ג", "אומר", "לשבטיך", "ושפטו", "מצוה", "בשבט", "לדון", "את", "שבטו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev officials (tribes cities : Nat) : Nat := 2 * tribes + 2 * cities
abbrev judgesOwn (sameTribe tribeCourt : Bool) := !tribeCourt || sameTribe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 53).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 63).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 5 = ["שופטים", "לכל", "שבט", "ושבט", "מניין"]) ∧
    (officials 12 c = 24 + 2 * c) := by
  refine ⟨by decide, ?_⟩
  unfold officials
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 63).take 8 = ["רשב\"ג", "אומר", "לשבטיך", "ושפטו", "מצוה", "בשבט", "לדון", "את"]) ∧
    (judgesOwn s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JudgesForEveryTribe
