import VerifiedTalmud.Catalog
/-! 20a:3–4. The flags mark eating at the purity level of sacred food and the purpose of the cloth’s use being the purification water. Though he ate at that level all his life, his cloth was impure by treading for the purification water, but not for sacred food. The flags mark non-sacred food and its preparation at the purity of sacred food. Since his cloth was not impure for sacred food, non-sacred food prepared at that level is treated like sacred food. -/
namespace Talmud.YoseBenYoezerAndYohananBenGudgada
open Catalog

def paragraph3 : List String := ["אלא", "מסיפא", "יוסי", "בן", "יועזר", "היה", "חסיד", "שבכהונה", "והיתה", "מטפחתו", "מדרס", "לקודש", "יוחנן", "בן", "גודגדא", "היה", "אוכל", "על", "טהרת", "הקודש", "כל", "ימיו", "והיתה", "מטפחתו", "מדרס", "לחטאת"]
def paragraph4 : List String := ["לחטאת", "אין", "לקודש", "לא", "אלמא", "קסבר", "חולין", "שנעשו", "על", "טהרת", "קודש", "כקודש", "דמו"]

def words : List String := paragraph3 ++ paragraph4
abbrev clothImpureFor (eatsAtSacredLevel forPurificationWater : Bool) := forPurificationWater || !eatsAtSacredLevel
abbrev treatedAsSacred (hullin preparedInSacredPurity : Bool) := !hullin || preparedInSacredPurity

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 2).take 3 = ["יוסי", "בן", "יועזר"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 12).take 3 = ["יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 15).take 11 = ["היה", "אוכל", "על", "טהרת", "הקודש", "כל", "ימיו", "והיתה", "מטפחתו", "מדרס", "לחטאת"]) ∧
    (clothImpureFor true true = true ∧ clothImpureFor true false = false ∧ clothImpureFor false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 30).take 9 = ["אלמא", "קסבר", "חולין", "שנעשו", "על", "טהרת", "קודש", "כקודש", "דמו"]) ∧
    (treatedAsSacred true true = true ∧ treatedAsSacred true false = false ∧ treatedAsSacred false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.YoseBenYoezerAndYohananBenGudgada
