import VerifiedTalmud.Catalog
/-! 14b:6. The first flag marks a doubtful flaw that entered the family. The concern depends on whether people can identify those who carry it. Mamzerim are recognised, so the second flag is true for them. Rabbi Shimon ben Menasya taught the same. -/
namespace Talmud.UnrecognisedFlawInFamily
open Catalog

def words : List String := ["ותו", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר'", "מאיר", "וכן", "היה", "ר\"ש", "בן", "מנסיא", "אומר", "כדבריו", "איזוהי", "אלמנת", "עיסה", "כל", "שנטמע", "בה", "ספק", "חלל", "מכירין", "ישראל", "ממזרים", "שביניהן", "ואין", "מכירין", "חללין", "שביניהן", "והא", "אמרת", "רישא", "חלל", "כשר"]

abbrev assimilationConcern (flawEntered recognised : Bool) := flawEntered && !recognised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 4 = ["בן", "אלעזר", "אומר", "משום"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 11).take 2 = ["בן", "מנסיא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 18).take 5 = ["כל", "שנטמע", "בה", "ספק", "חלל"]) ∧
    (assimilationConcern true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 23).take 8 = ["מכירין", "ישראל", "ממזרים", "שביניהן", "ואין", "מכירין", "חללין", "שביניהן"]) ∧
    (assimilationConcern f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UnrecognisedFlawInFamily
