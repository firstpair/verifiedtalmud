import VerifiedTalmud.Catalog
/-! 49b:2. The first flag marks that the convert is alive, the second that the woman was injured and miscarried; then the payment for the offspring goes to him. The first flag marks one baraita making him liable, the second the other exempting him; the two conflict, which is a dispute of tanna’im for Rabba and needs another answer for Rav Ḥisda. -/
namespace Talmud.ConvertsWifeMiscarries
open Catalog

def words : List String := ["לימא", "כתנאי", "בת", "ישראל", "שנשאת", "לגר", "ונתעברה", "ממנו", "וחבל", "בה", "בחיי", "הגר", "נותן", "דמי", "ולדות", "לגר", "לאחר", "מיתת", "הגר", "תני", "חדא", "חייב", "ותני", "חדא", "פטור", "מאי", "לאו", "תנאי", "נינהו", "לרבה", "ודאי", "תנאי", "היא", "אלא", "לרב", "חסדא", "מי", "לימא", "תנאי", "היא"]

abbrev paysConvert (convertAlive injured : Bool) := convertAlive && injured
abbrev rulingsConflict (liable exempt : Bool) := liable && exempt

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 29).take 2 = ["לרבה", "ודאי"]) else
  if p = «rav-chisda» then decide ((words.drop 34).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 10).take 6 = ["בחיי", "הגר", "נותן", "דמי", "ולדות", "לגר"]) ∧
    (paysConvert true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 6 = ["תני", "חדא", "חייב", "ותני", "חדא", "פטור"]) ∧
    (rulingsConflict true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ConvertsWifeMiscarries
