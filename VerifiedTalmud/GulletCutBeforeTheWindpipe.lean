import VerifiedTalmud.Catalog
/-! 32b:2–3. The first flag marks cutting the gullet before the windpipe was severed, the second that it was severed. Cut first, the animal was disqualified through its slaughter and is not an unslaughtered carcass. Then another cause disqualified it, and it is an unslaughtered carcass. Rav Aḥa bar Huna, who cites the baraita, has no catalog entry. -/
namespace Talmud.GulletCutBeforeTheWindpipe
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "לא", "קשיא", "כאן", "ששחט", "ולבסוף", "פסק", "כאן", "שפסק", "ולבסוף", "שחט", "שחט", "ולבסוף", "פסק", "נפסלת", "בשחיטה", "היא", "פסק", "ולבסוף", "שחט", "כי", "דבר", "אחר", "גרם", "לה", "ליפסל", "דמיא"]
def paragraph3 : List String := ["איתיביה", "רב", "אחא", "בר", "הונא", "לרבא", "שחט", "את", "הוושט", "ופסק", "את", "הגרגרת", "פסק", "את", "הגרגרת", "ואחר", "כך", "שחט", "את", "הוושט", "נבלה"]

def words : List String := paragraph2 ++ paragraph3
abbrev isNeveila (cutBeforeSever severed : Bool) := severed && !cutBeforeSever

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["שחט", "ולבסוף", "פסק", "נפסלת", "בשחיטה", "היא"]) ∧
    (isNeveila true true = false ∧ isNeveila c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 40).take 9 = ["פסק", "את", "הגרגרת", "ואחר", "כך", "שחט", "את", "הוושט", "נבלה"]) ∧
    (isNeveila false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GulletCutBeforeTheWindpipe
