import VerifiedTalmud.Catalog
/-! 70b:12. The verse joins slaughter to rejoicing, so the slaughter itself must fall on the Festival. Rabbi Elazar is taken as ben Pedat, whom Ulla regularly cites. The flags record the offering of rejoicing and the Festival offering. Neither is discharged. -/
namespace Talmud.EveSlaughterNotForJoy
open Catalog

def words : List String := ["אמר", "עולא", "אמר", "רבי", "אלעזר", "שלמים", "ששחטן", "מערב", "י\"ט", "אינו", "יוצא", "בהן", "לא", "משום", "שמחה", "ולא", "משום", "חגיגה", "משום", "שמחה", "דכתיב", "(דברים", "כז,", "ז)", "וזבחת", "ושמחת", "בעינן", "זביחה"]

abbrev rejoices (slaughteredOnFestival eatenOnFestival : Bool) := slaughteredOnFestival && eatenOnFestival
abbrev discharged (joy festivalOffering : Bool) := joy || festivalOffering

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 4 = ["וזבחת", "ושמחת", "בעינן", "זביחה"]) ∧
    (rejoices s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (j h : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 9 = ["אינו", "יוצא", "בהן", "לא", "משום", "שמחה", "ולא", "משום", "חגיגה"]) ∧
    (discharged j h = false ↔ j = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases h <;> decide

end Talmud.EveSlaughterNotForJoy
