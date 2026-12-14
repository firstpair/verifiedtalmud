import VerifiedTalmud.Catalog
/-! 16a:12–13. The first flag takes Rabbi Eliezer’s view; the second says a later examination found her clean. Rav Sheshet compares the dispute of Rav and Shmuel to this one. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus. She is examined, and a clean result leaves her pure. Rabbi Meir and the Sages hold the same two positions in the parallel baraita. Rabbi Yehoshua is taken as Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.ExaminationAfterTheExpectedPeriod
open Catalog

def paragraph12 : List String := ["אמר", "רב", "ששת", "כתנאי", "ר'", "אליעזר", "אומר", "טמאה", "נדה"]
def paragraph13 : List String := ["ורבי", "יהושע", "אומר", "תבדק", "והני", "תנאי", "כי", "הני", "תנאי", "דתניא", "רבי", "מאיר", "אומר", "טמאה", "נדה", "וחכ\"א", "תבדק"]

def words : List String := paragraph12 ++ paragraph13
abbrev impureRetroactively (eliezerView examinedClean : Bool) := eliezerView || !examinedClean

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 4 = ["אליעזר", "אומר", "טמאה", "נדה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 4 = ["ורבי", "יהושע", "אומר", "תבדק"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 4 = ["רבי", "מאיר", "אומר", "טמאה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["אליעזר", "אומר", "טמאה", "נדה"]) ∧
    (impureRetroactively true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 4 = ["ורבי", "יהושע", "אומר", "תבדק"]) ∧
    (impureRetroactively false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExaminationAfterTheExpectedPeriod
