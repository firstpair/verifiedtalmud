import VerifiedTalmud.Catalog
/-! 136a:1–2. The flag records the wording Rav Ḥisda cites. The model does not decide its legal effect. Record the ruling stated in Shmuel’s name and in Rav Naḥman’s name. The transmitters Rav Yehuda and Rava are witnesses in the text only. -/
namespace Talmud.WriteAndGiveRuling
open Catalog

def paragraph1 : List String := ["כדאמר", "רב", "חסדא", "וקנינא", "מיניה", "מוסיף", "על", "מתנתא", "דא", "ה\"נ", "דאמר", "אף", "כתובו", "וחתומו", "והבו", "ליה"]
def paragraph2 : List String := ["איתמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כותבין", "ונותנין", "וכן", "אמר", "רבא", "אמר", "רב", "נחמן", "הלכה", "כותבין", "ונותנין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ruling (p : Person) : Option Bool := if p = «shmuel-(amora)» ∨ p = «rav-nachman-b-yaakov» then some true else none
abbrev written (addition : Bool) := addition

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["מוסיף", "על", "מתנתא", "דא"]) ∧
    (written a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 3 = ["הלכה", "כותבין", "ונותנין"]) ∧
    (ruling «shmuel-(amora)» = ruling «rav-nachman-b-yaakov» ∧ ruling «shmuel-(amora)» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WriteAndGiveRuling
