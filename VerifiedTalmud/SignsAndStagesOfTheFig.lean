import VerifiedTalmud.Catalog
/-! 47a:11–12. Count one opinion for each of the four Sages in the mishna; three of them are named in full: Rabbi Yosei HaGelili, ben Azzai and Rabbi Yosei. Number the unripe fig 1, the ripening fig 2 and the ripe fig 3. Rabba bar bar Ḥana cites Rav on when figs are called ripening. -/
namespace Talmud.SignsAndStagesOfTheFig
open Catalog

def paragraph11 : List String := ["איזהו", "סימנין", "ר'", "יוסי", "הגלילי", "אומר", "משיעלה", "הקמט", "תחת", "הדד", "ר\"ע", "אומר", "משיטו", "הדדים", "בן", "עזאי", "אומר", "משישחיר", "הפיטומת", "רבי", "יוסי", "אומר", "כדי", "שיהא", "נותן", "ידו", "על", "העוקץ", "והוא", "שוקע", "ושוהא", "לחזור"]
def paragraph12 : List String := ["גמ׳", "פגה", "עודה", "תנוקת", "כדכתיב", "(שיר", "השירים", "ב׳:י״ג", ")", "התאנה", "חנטה", "פגיה", "בוחל", "אלו", "ימי", "הנעורים", "כדתנן", "התאנים", "משיבחלו", "ואמר", "רבה", "בר", "בר", "חנה", "אמר", "רב", "משילבין", "ראשיהן"]

def words : List String := paragraph11 ++ paragraph12
abbrev stageOf (child youngWoman : Bool) : Nat := if child then 1 else if youngWoman then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 14).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 52).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav» then decide ((words.drop 56).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (g a z y : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["איזהו", "סימנין"]) ∧
    (g = 1 → a = 1 → z = 1 → y = 1 → g + a + z + y = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 3 = ["פגה", "עודה", "תנוקת"]) ∧
    (stageOf true false = 1 ∧ stageOf false true = 2 ∧ stageOf false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsAndStagesOfTheFig
