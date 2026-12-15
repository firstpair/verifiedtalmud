import VerifiedTalmud.Catalog
/-! 20a:10–11. It counts only to make throwing liable; one may not carry within it. The first flag is that it is a valid partition; the second that it was put up deliberately on Shabbat. Only when the partition was erected deliberately, as a penalty. The first flag is that it is a valid partition; the second that it was put up deliberately on Shabbat. -/
namespace Talmud.PartitionMadeOnPurpose
open Catalog

def paragraph10 : List String := ["ולאו", "אתמר", "עלה", "אמר", "ר\"נ", "לא", "שנו", "אלא", "לזרוק", "אבל", "לטלטל", "לא"]
def paragraph11 : List String := ["כי", "איתמר", "דר\"נ", "אמזיד", "איתמר"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayCarry (validPartition deliberate : Bool) : Bool := validPartition && !deliberate

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["ר\"נ"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 7 = ["לא", "שנו", "אלא", "לזרוק", "אבל", "לטלטל", "לא"]) ∧
    (mayCarry true true = false ∧ mayCarry false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 2 = ["אמזיד", "איתמר"]) ∧
    (mayCarry true false = true ∧ mayCarry v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PartitionMadeOnPurpose
