import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46a:22–23. The first flag says the heifer has borne young, the second that the place yields crops. Rabbi Yoḥanan ben Shaul: something that bore no fruit is broken in a place that bears none, to atone for one not allowed to bear fruit. A forceful stream bed yields no crops, which matches the second condition; both conditions must hold. -/
namespace Talmud.UnfruitfulHeiferAtAStream
open Catalog

def paragraph22 : List String := ["א\"ר", "יוחנן", "בן", "שאול", "מפני", "מה", "אמרה", "תורה", "הביא", "עגלה", "בנחל", "אמר", "הקב\"ה", "יבא", "דבר", "שלא", "עשה", "פירות", "ויערף", "במקום", "שאין", "עושה", "פירות", "ויכפר", "על", "מי", "שלא", "הניחו", "לעשות", "פירות", "מאי", "פירות", "אילימא", "פריה", "ורביה", "אלא", "מעתה", "אזקן", "ואסריס", "ה\"נ", "דלא", "ערפינן", "אלא", "מצות"]
def paragraph23 : List String := ["ומורידין", "אותה", "אל", "נחל", "איתן", "איתן", "כמשמעו", "קשה", "תנו", "רבנן", "מנין", "לאיתן", "שהוא", "קשה", "שנאמר"]

def words : List String := paragraph22 ++ paragraph23
abbrev fitting (heiferBore placeYields : Bool) : Bool := !heiferBore && !placeYields

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-shaul» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-shaul» = true ∧
     (words.drop 13).take 5 = ["יבא", "דבר", "שלא", "עשה", "פירות"]) ∧
    (fitting false false = true ∧ fitting true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yohanan-b-shaul» = true ∧
     (words.drop 49).take 3 = ["איתן", "כמשמעו", "קשה"]) ∧
    (fitting a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnfruitfulHeiferAtAStream
