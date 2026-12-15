import VerifiedTalmud.Catalog
/-! 113a:11–12. One does not presume there is blood in the intestines, so they need no salting. The first flag marks intestines, the second meat. Only on a perforated vessel, so the expelled blood drains away. -/
namespace Talmud.MesharshiyaAndShmuelOnSaltedMeat
open Catalog

def paragraph11 : List String := ["אמר", "רב", "משרשיא", "אין", "מחזיקין", "דם", "בבני", "מעיים", "תרגמא", "אכרכשא", "ומעייא", "והדרא", "דכנתא"]
def paragraph12 : List String := ["אמר", "שמואל", "אין", "מניחין", "בשר", "מליח", "אלא", "ע\"ג", "כלי", "מנוקב"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsSalting (intestines flesh : Bool) : Bool := flesh && !intestines
abbrev mayRest (salted perforated : Bool) : Bool := !salted || perforated

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 1).take 2 = ["רב", "משרשיא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["אין", "מחזיקין", "דם", "בבני", "מעיים"]) ∧
    (needsSalting true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 8 = ["אין", "מניחין", "בשר", "מליח", "אלא", "ע\"ג", "כלי", "מנוקב"]) ∧
    (mayRest true false = false ∧ mayRest true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MesharshiyaAndShmuelOnSaltedMeat
