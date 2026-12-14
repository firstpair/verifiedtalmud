import VerifiedTalmud.Catalog
/-! 111b:1–3. Pinching is its preparation inside and slaughter its preparation outside; one who slaughtered outside and offered outside is liable. The first flag is a preparation done inside; the second that it was pinched. What prepares it inside exempts it outside, and what prepares it outside exempts it inside. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.BirdPinchedOrSlaughteredOutside
open Catalog

def paragraph1 : List String := ["שחט", "בחוץ", "והעלה", "בחוץ", "חייב"]
def paragraph2 : List String := ["נמצא", "דרך", "הכשירו", "בפנים", "פטורו", "בחוץ", "דרך", "הכשירו", "מבחוץ", "פטורו", "בפנים"]
def paragraph3 : List String := ["ר\"ש", "אומר", "כל", "שחייבין", "עליו", "בחוץ", "חייבין", "על", "כיוצא", "בו", "בפנים", "שהעלה", "בחוץ", "חוץ", "מן", "השוחט", "בפנים", "ומעלה", "בחוץ:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liableBird (prepInside pinched : Bool) := prepInside == pinched

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 4 = ["ר\"ש", "אומר", "כל", "שחייבין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["שחט", "בחוץ", "והעלה", "בחוץ", "חייב"]) ∧
    (liableBird false false = true ∧ liableBird true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["דרך", "הכשירו", "בפנים", "פטורו", "בחוץ"]) ∧
    (liableBird i i = true ∧ liableBird false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BirdPinchedOrSlaughteredOutside
