import VerifiedTalmud.Catalog
/-! 80a:1–3. Rava’s reading: conviction needs a single identified shooter; with two or more candidates both go free. Rabbi Yose adds that this holds even if Abba Ḥalafta were one of them, so a righteous companion does not mark the other as the shooter. The first flag selects Rabbi Yehuda’s view, the second marks the mixing. The first tanna stones them all; Rabbi Yehuda places them in a vaulted chamber instead. -/
namespace Talmud.ArrowFromBetweenTwoMen
open Catalog

def paragraph1 : List String := ["אי", "הכי", "היינו", "דקתני", "עלה", "אמר", "ר'", "יוסי", "אפילו", "אבא", "חלפתא", "ביניהן"]
def paragraph2 : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "שנים", "שהיו", "עומדין", "ויצא", "חץ", "מביניהם", "והרג", "שניהם", "פטורין", "וא\"ר", "יוסי", "אפילו", "אבא", "חלפתא", "ביניהן"]
def paragraph3 : List String := ["ושור", "שנגמר", "דינו", "שנתערב", "בשוורין", "אחרים", "מעלייא", "סוקלין", "אותן", "ר'", "יהודה", "אומר", "כונסין", "אותן", "לכיפה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev convicted (candidates : Nat) : Prop := candidates = 1
abbrev stoneAll (yehudaView mixedIn : Bool) := mixedIn && !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «abba-halafta» then decide ((words.drop 9).take 2 = ["אבא", "חלפתא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 1 = ["יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 9 = ["שנים", "שהיו", "עומדין", "ויצא", "חץ", "מביניהם", "והרג", "שניהם", "פטורין"]) ∧
    (¬ convicted (n + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold convicted
  omega

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 5 = ["יהודה", "אומר", "כונסין", "אותן", "לכיפה"]) ∧
    (stoneAll true m = false ∧ stoneAll false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ArrowFromBetweenTwoMen
