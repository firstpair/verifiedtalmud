import VerifiedTalmud.Catalog
/-! 93a:3–4. The flag records that the object of the vow already exists. Her hands exist, though their future work does not. The chain continues from Rabbi Meir to Rabbi Eliezer ben Yaakov and Rabbi Akiva. Rabbi Eliezer ben Yaakov has a namesake and is not coded. -/
namespace Talmud.ChainOfAgreement
open Catalog

def paragraph3 : List String := ["הא", "איתמר", "עלה", "א\"ר", "הונא", "בריה", "דרב", "יהושע", "באומרת", "יקדשו", "ידי", "לעושיהם", "דידים", "איתנהו", "בעלמא"]
def paragraph4 : List String := ["ופליגא", "דרב", "נחמן", "בר", "יצחק", "דאמר", "רב", "נחמן", "בר", "יצחק", "רב", "הונא", "כרב", "ורב", "כרבי", "ינאי", "ורבי", "ינאי", "כרבי", "חייא", "ור'", "חייא", "כרבי", "ורבי", "כרבי", "מאיר", "ור\"מ", "כרבי", "אליעזר", "בן", "יעקב", "ור'", "אליעזר", "בן", "יעקב", "כר'", "עקיבא", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]

def words : List String := paragraph3 ++ paragraph4
abbrev effective (inWorld : Bool) := inWorld
abbrev agreesWith (p : Person) : Option Person := if p = «rav-huna» then some «rav» else if p = «rav» then some «rabbi-yannai» else if p = «rabbi-yannai» then some «rabbi-chiyya» else if p = «rabbi-chiyya» then some «rabi» else if p = «rabi» then some «rabbi-meir» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 3 = ["רב", "הונא", "כרב"]) else
  if p = «rav» then decide ((words.drop 27).take 2 = ["כרב", "ורב"]) else
  if p = «rabbi-yannai» then decide ((words.drop 30).take 1 = ["ינאי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 34).take 1 = ["חייא"]) else
  if p = «rabi» then decide ((words.drop 36).take 3 = ["חייא", "כרבי", "ורבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 39).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 51).take 1 = ["עקיבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 7 = ["באומרת", "יקדשו", "ידי", "לעושיהם", "דידים", "איתנהו", "בעלמא"]) ∧
    (effective w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 10 = ["רב", "הונא", "כרב", "ורב", "כרבי", "ינאי", "ורבי", "ינאי", "כרבי", "חייא"]) ∧
    (agreesWith «rav-huna» = some «rav» ∧ agreesWith «rav» = some «rabbi-yannai» ∧ agreesWith «rabbi-yannai» = some «rabbi-chiyya» ∧ agreesWith «rabbi-chiyya» = some «rabi» ∧ agreesWith «rabi» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChainOfAgreement
