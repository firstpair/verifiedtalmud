import VerifiedTalmud.Catalog
/-! 103a:15. The first flag marks that slaughtering the Paschal lamb, a full labor, overrides Shabbat; the second that the act in question is only a rabbinic prohibition (shevut). Given the premise, a shevut act overrides as well. Rabbi Eliezer is the Tanna Rabbi Eliezer ben Hyrcanus. For acts prohibited only as shevut the conclusion depends on the premise that labor itself overrides Shabbat; Rav Yosef raises the mishna as an objection. -/
namespace Talmud.ShevutByAFortiori
open Catalog

def words : List String := ["מתיב", "רב", "יוסף", "אמר", "רבי", "אליעזר", "ק\"ו", "ומה", "שחיטה", "שהיא", "משום", "מלאכה", "דוחה", "את", "השבת", "אלו", "שמשום", "שבות", "אינו", "דין", "שידחו", "את", "השבת"]

abbrev aFortiori (laborOverrides isShevut : Bool) : Bool := laborOverrides && isShevut

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 8 = ["ומה", "שחיטה", "שהיא", "משום", "מלאכה", "דוחה", "את", "השבת"]) ∧
    (aFortiori true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 8 = ["אלו", "שמשום", "שבות", "אינו", "דין", "שידחו", "את", "השבת"]) ∧
    (aFortiori l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShevutByAFortiori
