import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:21–23. The first flag says the woman is Jewish, the second that relations with her are forbidden. With a forbidden Jewish woman he is judged by Jewish law; otherwise by Noahide law. Method 0 is strangulation, 2 stands for any other. For the school of Menashe every death penalty stated for descendants of Noah is strangulation. Rabbi Meir is named in the same span, where his view is questioned next. -/
namespace Talmud.NoahidesAndJewishForbiddenRelations
open Catalog

def paragraph21 : List String := ["בא", "על", "עריות", "ישראל", "נידון", "בדיני", "ישראל", "בא", "על", "עריות", "בן", "נח", "נידון", "בדיני", "בן", "נח", "ואנו", "אין", "לנו", "אלא", "נערה", "המאורסה", "בלבד"]
def paragraph22 : List String := ["ונחשוב", "נמי", "נכנסה", "לחופה", "ולא", "נבעלה", "האי", "תנא", "תנא", "דבי", "מנשה", "הוא", "דאמר", "כל", "מיתה", "האמורה", "לבני", "נח", "אינו", "אלא", "חנק", "אידי", "ואידי", "חנק", "הוא"]
def paragraph23 : List String := ["וסבר", "רבי", "מאיר", "כל", "ערוה", "שבית", "דין", "של", "ישראל", "ממיתין", "עליה", "בן", "נח", "מוזהר", "עליה", "והא", "תניא", "גר"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev judgedAsJew (victimJewish forbidden : Bool) : Bool := victimJewish && forbidden
abbrev deathFor (schoolOfMenashe : Bool) (method : Nat) : Nat := if schoolOfMenashe then 0 else method

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 49).take 2 = ["רבי", "מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «school-of-menashe-sanhedrin» then decide ((paragraph22.drop 9).take 2 = ["דבי", "מנשה"]) else
  false

theorem textualCase (v : Bool) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["בא", "על", "עריות", "ישראל", "נידון", "בדיני", "ישראל"]) ∧
    (judgedAsJew v true = v ∧ judgedAsJew v false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 8 = ["כל", "מיתה", "האמורה", "לבני", "נח", "אינו", "אלא", "חנק"]) ∧
    (deathFor true 2 = 0 ∧ deathFor false 2 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoahidesAndJewishForbiddenRelations
